param(
    [string]$LeanHome = (Join-Path (Split-Path -Parent $PSScriptRoot) 'lean-4.37.1-windows'),
    [string]$MathlibHome = (Join-Path (Split-Path -Parent $PSScriptRoot) 'mathlib4-4.37.1')
)
$ErrorActionPreference = 'Stop'
$oldPath = $env:Path
$oldSearch = $env:LEAN_PATH
$oldEncoding = [Console]::OutputEncoding
$timer = [Diagnostics.Stopwatch]::StartNew()
$LeanHome = (Resolve-Path -LiteralPath $LeanHome).Path
$MathlibHome = (Resolve-Path -LiteralPath $MathlibHome).Path
$bin = Join-Path $LeanHome 'bin'
$lean = Join-Path $bin 'lean.exe'
$leanc = Join-Path $bin 'leanc.exe'
$replay = Join-Path $bin 'leanchecker.exe'
$mathPath = Join-Path $MathlibHome '.lake\build\lib\lean'
if (!(Test-Path -LiteralPath (Join-Path $mathPath 'Mathlib\Data\Nat\Prime\Basic.olean'))) {
    throw 'Build the Mathlib dependencies first. See README.md.'
}
$mods = @('Defs','Checker','Counting','Residue','Sound','Reduction','MathBridge','Sharp','Finite','Greedy','ProductBound','Barrier','Main')
$build = Join-Path $PSScriptRoot ('.build-' + [guid]::NewGuid().ToString('N').Substring(0,10))
New-Item -ItemType Directory -Path $build | Out-Null
foreach ($mod in $mods) {
    $src = Join-Path $PSScriptRoot "$mod.lean"
    if (Select-String -LiteralPath $src -Pattern '\b(sorry|admit|axiom)\b' -Quiet -Encoding utf8) {
        throw "Review forbidden placeholder in $mod.lean"
    }
    Copy-Item -LiteralPath $src -Destination $build
}
function Invoke-CheckedCommand {
    param([string]$Program, [string[]]$Arguments)
    & $Program @Arguments
    if ($LASTEXITCODE -ne 0) { throw "$Program $Arguments exited with code $LASTEXITCODE" }
}
Push-Location -LiteralPath $build
try {
    [Console]::OutputEncoding = [Text.UTF8Encoding]::new($false)
    $env:Path = "$bin;" + $oldPath
    $paths = @($build, $mathPath)
    foreach ($dep in Get-ChildItem -LiteralPath "$MathlibHome\.lake\packages" -Directory) {
        $lib = Join-Path $dep.FullName '.lake\build\lib\lean'
        if (Test-Path -LiteralPath $lib) { $paths += $lib }
    }
    $env:LEAN_PATH = $paths -join ';'
    Write-Output 'Clean build from thirteen Lean source files'
    Invoke-CheckedCommand $lean @('--version')
    foreach ($mod in $mods) {
        Write-Output "[build] $mod"
        $opts = @('-o', "$mod.olean")
        if ($mod -in @('Defs', 'Checker')) { $opts += @('-c', "$mod.c") }
        if ($mod -eq 'Sharp') {
            Write-Output '[native] compiling Defs.c and Checker.c for the two finite checks'
            Invoke-CheckedCommand $leanc @('-O3','-shared','-DLEAN_EXPORTING','-o','Sieve.dll','Defs.c','Checker.c')
            $dll = (Resolve-Path -LiteralPath 'Sieve.dll').Path
        }
        if ($mod -in @('Sharp','Finite')) {
            $opts += "--plugin=$dll=initialize_Checker"
        }
        $opts += "$mod.lean"
        Invoke-CheckedCommand $lean $opts
    }
    Write-Output '[C] cross-check via rolling sums and Eratosthenes'
    Copy-Item -LiteralPath (Join-Path $PSScriptRoot 'CompactCheck.c') -Destination $build
    Invoke-CheckedCommand $leanc @('-std=c11','-O3','-Wall','-Wextra','-o','CompactCheck.exe','CompactCheck.c')
    Invoke-CheckedCommand (Join-Path $build 'CompactCheck.exe') @()
    Write-Output '[replay] local declarations, retaining the two native_decide dependencies'
    Invoke-CheckedCommand $replay (@('-v') + $mods)
    Write-Output "PASS. Elapsed seconds: $([int]$timer.Elapsed.TotalSeconds)"
}
finally {
    Pop-Location
    $env:Path = $oldPath
    $env:LEAN_PATH = $oldSearch
    [Console]::OutputEncoding = $oldEncoding
}
