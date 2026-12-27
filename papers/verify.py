"""Rebuild the selected Lean statements. No downloads or in-place build files."""
from pathlib import Path
import hashlib, os, re, shutil, subprocess, sys, tempfile

ROOT=Path(__file__).resolve().parent
SRC=ROOT/'checks'
MODULES=['DecimalTransfer', 'ActualPrimes', 'Residues', 'Visits', 'Selection', 'Predictable', 'Offsets', 'AdaptiveMass', 'PathProjection', 'EntropyScales', 'RealScales', 'SieveConclusion', 'RealCount', 'PathRates', 'LogCount', 'VisitBudget', 'VisitBounds', 'VisitSplit', 'VisitDyadic', 'VisitScales', 'VisitConstruction', 'JoiningUniformity', 'ComponentLimit', 'CylinderSpace', 'FiniteEntropy', 'JointEntropy', 'GapEntropy', 'GapSupply', 'DigitFrequency', 'ChosenScales', 'BadTransfer', 'BlockTransfer', 'ScaleInputs', 'SharedWindows', 'PairMoments', 'PaperMoments', 'FourierHit', 'FourierData', 'FourierProduct', 'FourierResidues', 'SieveFourier', 'RationalGrid', 'FourierRoot', 'LargeSieveGrid', 'FourierBlocks', 'ConvolutionCoeffs', 'GridSieve', 'GridTransfer', 'SieveReduction', 'CarryCells', 'SymbolicCarries', 'RateBlocks', 'RealBlocks', 'CylinderLimit', 'MeasureLimit', 'ShannonTerm', 'ConditionalEntropy', 'ShannonLimit', 'CircleDigits', 'CircleArrays', 'CircleRefinement', 'CircleSubadditive', 'CircleRates', 'CircleContinuity', 'CircleProjection', 'CircleInput', 'CircleLift', 'ClopenLaws', 'StationaryLaws', 'CircleUniform', 'CircleJoinings', 'CircleComponents', 'CircleProduct', 'CountableLaws', 'Mixtures', 'CircleMixtures', 'CircleErgodic', 'CircleDimension', 'PrefixTree', 'PrefixVariance', 'FejerBall', 'Decay', 'DecayFactor', 'SmoothParameters', 'SmoothOffsets', 'IncrementSystem', 'SmoothStep', 'PrefixCopies', 'SmoothOffsetMajority', 'GoodWords', 'IndependentSteps', 'PrefixPotential', 'IncrementHoeffding', 'Increment', 'SmoothAnalytic', 'SmoothOffsetFibers', 'TrimmedLaw', 'FiniteSmoothing', 'CanonicalWords', 'LongBlocks', 'WordSmoothing', 'DecimalSmoothing', 'SmoothedSieve', 'HeavyCarry', 'HeavyCells', 'HeavyLimit', 'Trimming', 'TrimmingFrequency', 'VarianceError', 'PastEntropy', 'VariancePositive', 'TailTruncation', 'FrequencyMaximal', 'FrequencyOrbit', 'ProcessSmoothing', 'SmoothReduction', 'HeavyGeometry', 'HeavyDimension', 'FloorTails', 'CircleTails', 'SmoothDynamics', 'SmoothConclusion', 'CodeSplit', 'CodeBudget', 'CodeTree', 'HeavyRecurrence', 'MissMeasure', 'CodeVisits', 'CodeMass', 'CodeDimension', 'PowerStationary', 'FinitePowerCore', 'FinitePower', 'SmoothDimension', 'CanonicalTails', 'RatioLimit', 'ExtensionLaw', 'ExtensionErgodic', 'CircleExtension', 'PastRatios', 'ProjectionFinite', 'Prediction', 'GrowthImpossible', 'PredictionCost', 'PredictionWindow', 'PredictionJoint', 'PredictionEntropy', 'PredictionStep', 'PastProjection', 'ObtainPrediction', 'CircleSource', 'ConvolutionTheorem', 'DigitInteger', 'DigitEndpoint', 'ExplicitConvolution', 'DigitCorrelation', 'DigitReversal', 'DigitEntropy', 'DigitSmoothing', 'DigitDensity', 'DigitConcave', 'LateScales', 'ActualProcess', 'ObservedWindows', 'ArithmeticInputs', 'ShiftSpace', 'PositiveTable', 'FiniteSample', 'DigitClopen', 'ScoreHistory', 'GapDigits', 'GapWitness', 'GapWords', 'GapTables', 'GapFlanks', 'ActualWindow', 'ActualObserved', 'WordLayout', 'WordPieces', 'WordMarginals', 'WordReference', 'MissFlags', 'MissBridge', 'SampleModes', 'Targets', 'SampleGrids', 'SamplePackaging', 'SampleValues', 'MakeHits', 'ScaleFacts', 'WordProduct', 'WordLengths', 'SingleScale', 'BuildArrays', 'WindowCode', 'AveragedEntropy', 'Empirical', 'PathRun', 'PathWitness', 'LongPaths', 'LegalCompact', 'InvariantSplit', 'EntropySplit', 'SplitMax', 'ExtremeSource', 'PrimeExhaustion', 'StationarySource', 'ArithmeticClosure', 'FiniteExhaustion', 'SieveMatrix', 'SieveRadius', 'SieveLimit', 'SieveStrict', 'RelativeDecrease', 'RealCutoff', 'RootDichotomy', 'SuffixTheorem', 'PrimeExhaustionLimit', 'GeneratorEntropy', 'PartitionRate', 'CellBlocks', 'LowerKS', 'GeneratorCompare', 'GeneratorPredict', 'ApproxCells', 'UpperKS', 'CircleQuotient', 'PartitionTransport', 'QuotientPower', 'CircleTheorem']
ALLOWED={'propext','Classical.choice','Quot.sound'}
def require(ok,msg):
    if not ok:
        raise RuntimeError(msg)

def run(cwd,env,*args):
    r=subprocess.run(args,cwd=cwd,env=env,capture_output=True,encoding='utf8',errors='replace')
    require(r.returncode==0 and not r.stderr.strip(),r.stdout+'\n'+r.stderr)
    return r.stdout.strip()

def check_manifest():
    manifest=(ROOT/'SHA256SUMS').read_text('ascii').splitlines()
    paths=set()
    for line in manifest:
        digest, name=line.split('  ',1)
        path=(ROOT/name).resolve()
        require(ROOT in path.parents and name not in paths,name)
        paths.add(name)
        require(hashlib.sha256(path.read_bytes()).hexdigest()==digest,'Checksum mismatch: '+name)
    require(paths=={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*')
                    if p.is_file() and p!=ROOT/'SHA256SUMS'},'Please extract to an empty directory.')

def rebuild():
    lean=shutil.which(os.environ.get('LEAN_EXE','lean'))
    require(lean,'Set LEAN_EXE or put Lean 4.37.1 on PATH.')
    lean=str(Path(lean).absolute())
    env=os.environ.copy()
    ver=run(ROOT,env,lean,'--version')
    require('version 4.37.1,' in ver,ver)
    require({p.stem for p in SRC.glob('*.lean')}==set(MODULES),'Unexpected Lean files.')
    log=['Lean 4.37.1, warnings treated as errors. Selected axiom reports follow.']
    with tempfile.TemporaryDirectory(prefix='lean-review-') as directory:
        tmp=Path(directory)
        shutil.copy2(ROOT/'lean-toolchain',tmp/'lean-toolchain')
        paths=[tmp]
        if 'ActualPrimes' in MODULES or 'CylinderSpace' in MODULES:
            lib=os.environ.get('MATHLIB_HOME')
            require(lib,'Set MATHLIB_HOME to a built mathlib4 4.37.1 checkout.')
            base=Path(lib).resolve()/'.lake'
            main=base/'build/lib/lean'
            imports={imp for mod in MODULES for imp in re.findall(
                r'^import (Mathlib\.[\w.]+)$',(SRC/(mod+'.lean')).read_text('utf8'),re.M)}
            missing=[m for m in sorted(imports) if not (main/(m.replace('.','/')+'.olean')).is_file()]
            require(not missing, 'Build the required Mathlib modules first: '+', '.join(missing))
            paths.append(main)
            paths+=sorted(base.glob('packages/*/.lake/build/lib/lean'))
        env['LEAN_PATH']=os.pathsep.join(map(str,paths))
        from concurrent.futures import ThreadPoolExecutor
        # Dependencies are submitted before their importers. A clean build
        # directory and a fresh Lean path exclude previous local build files.
        def verify_module(m, dependencies):
            for d in dependencies:
                d.result()
            name=m+'.lean'
            code=(SRC/name).read_text('utf8')
            require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',code),'Disallowed source token in '+m)
            shutil.copy2(SRC/name,tmp/name)
            print('Checking '+name,flush=True)
            raw=run(tmp,env,lean,'-DwarningAsError=true','-o',m+'.olean',name)
            lines=re.sub(r"(?<=,)\s*\n\s*|(?<=\[)\s*\n\s*|(?<=:)\s*\n\s*", " ", raw).replace("[ ","[").splitlines()
            expected=re.findall(r'^#print axioms (\S+)\s*$',code,re.M)
            require(len(lines)==len(expected)>0,'Unexpected Lean output in '+name+': '+'\n'.join(lines))
            log=['',name]
            count=0
            for decl,line in zip(expected,lines):
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",line)
                if line.endswith(' does not depend on any axioms'):
                    clean=re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
                    require(clean and (clean[1]==decl or clean[1].endswith('.'+decl)),line)
                    log.append(line)
                    count+=1
                    continue
                require(match is not None,line)
                require(match[1]==decl or match[1].endswith('.'+decl),line)
                require(set(match[2].split(', '))<=ALLOWED,line)
                log.append(line)
                count+=1
            return log,count
        jobs=int(os.environ.get('VERIFY_JOBS','3'))
        futures={}
        count=0
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for m in MODULES:
                deps=re.findall(r'^import (\w+)$',(SRC/(m+'.lean')).read_text('utf8'),re.M)
                deps=[futures[d] for d in deps if d!='Std']
                futures[m]=pool.submit(verify_module,m,deps)
            for m in MODULES:
                section,number=futures[m].result()
                log.extend(section)
                count+=number
        log+=['',f'{len(MODULES)} modules and {count} selected axiom reports.']
        # Recheck the ordinary project constants against the external imports.
        shutil.copy2(ROOT/'Replay.lean',tmp/'Replay.lean')
        print('Replaying project declarations in the Lean kernel',flush=True)
        replay=run(tmp,env,lean,'-DwarningAsError=true','--run','Replay.lean',*MODULES)
        require(re.fullmatch('REPLAY PASS '+str(len(MODULES))+' modules, [1-9][0-9]* constants',replay),replay)
        print(replay,flush=True)
        log.append('Kernel replay passed for all project modules.')
    if 'ActualPrimes' in MODULES:
        for name in ['adversarial','controls']:
            got=run(SRC,env,sys.executable,'-I','-B',name+'.py')
            require(got==(SRC/(name+'.txt')).read_text('ascii').strip(),name+' regression')
            log.append(name+'.py matched its recorded finite checks.')
    return '\n'.join(log+['A: count and spectral radius theorems proved. B: convolution dimension theorem proved on AddCircle 1 with finite-partition KS entropy.'])+'\n'

if __name__=='__main__':
    check_manifest()
    answer=rebuild()
    require(answer==(ROOT/'checked.txt').read_text('utf8'),'Output differs from checked.txt')
    print(answer,end='')
    print('PASS')
