# 십진 좌측절단소수와 합성곱 거듭제곱

[English](README.md) · **한국어**

**김재식(Jaesik Kim)** · [ORCID 0009-0008-3220-5541](https://orcid.org/0009-0008-3220-5541) · [릴리스 목록](https://github.com/oathis/decimal-suffixes/releases)

[첫 논문과 검증 자료](#이전-논문) · [두 후속 논문의 RC1 릴리스](https://github.com/oathis/decimal-suffixes/releases/tag/suffixes-convolution-rc1)

## 함께 읽는 두 논문 · RC1 · 2026년 12월 28일

| 논문 | 원고 | DOI | Lean 4 증명 |
| --- | --- | --- | --- |
| A. [0을 허용하는 십진 좌측절단소수 개수의 준지수적 성장](https://www.alphaxiv.org/abs/2612.decimal-prime-suffixes-subexponential-growth) | [PDF](papers/DecimalSuffixes-Entropy-RC1.pdf) · [TeX](papers/DecimalSuffixes-Entropy-RC1.tex) | [10.83249/ky4s-2n45](https://doi.org/10.83249/ky4s-2n45) | [SuffixTheorem](papers/checks/SuffixTheorem.lean) |
| B. [원 위의 불변측도를 반복 합성곱할 때의 하우스도르프 하차원](https://www.alphaxiv.org/abs/2612.convolution-powers-invariant-measures-circle) | [PDF](papers/ConvolutionPowers-RC1.pdf) · [TeX](papers/ConvolutionPowers-RC1.tex) | [10.83249/9f3m-eq47](https://doi.org/10.83249/9f3m-eq47) | [CircleTheorem](papers/checks/CircleTheorem.lean) |

**논문 A**에서는 십진법으로 $n$자리인 양의 정수 가운데 비어 있지 않은 모든 접미사의 값이 소수인 정수를 센다. 이 개수를 $P(n)$이라 하자. 예를 들어 103의 접미사 3, 03, 103은 각각 3, 3, 103으로 읽히므로 103은 조건을 만족한다. 이 논문에서는 $\log(1+P(n))=o(n)$을 증명한다. 이런 정수가 무한히 많은지는 이 결과만으로 알 수 없다. 더 일반적으로, 10과 서로소인 소수들로 이루어진 집합에서 원소의 역수의 합이 발산한다고 하자. 이 집합의 유한 부분집합을 포함 관계에 따라 늘려 가며 전체를 빠짐없이 다루면, 각 단계의 체에 대응하는 그래프의 스펙트럼 반지름이 단조 비증가하며 1로 수렴함을 보인다.

**논문 B**에서는 원 위에서 정수 $a \ge 2$를 곱하는 사상에 대해 불변이고 에르고딕이며 엔트로피가 양수인 확률측도를 다룬다. 이 측도를 자기 자신과 반복해서 합성곱할 때, 그 결과로 얻는 측도의 하우스도르프 하차원이 1로 수렴함을 증명한다. 이는 [Lindenstrauss, Meiri, Peres의 논문 제10절 질문 2](https://arxiv.org/pdf/math/9905213#page=30)에 대한 답이다. 두 논문은 독립인 숫자 블록들의 합에 관한 추정을 공통으로 사용한다.

**두 논문의 주정리에는 모두 Lean 증명이 있다.** [증명 안내서](papers/README.md), [검증 스크립트](papers/verify.py), [검증 기록](papers/checked.txt)을 이용해 결과를 확인할 수 있다. 각 원고에는 형식 검증의 범위와 저자 및 AI 시스템의 기여를 밝혔다. 두 원고 모두 아직 독립적인 연구자의 동료심사를 거치지 않은 프리프린트다.

[두 논문의 인용 정보](papers/CITATIONS.bib) · [원고에 적용되는 CC BY 4.0](papers/LICENSE-DOCS.md) · [코드에 적용되는 MIT 라이선스](papers/LICENSE)

## 이전 논문

**0을 허용하는 십진 좌측절단소수의 개수 상한**

이하에서는 유한 계산으로 얻은 기존 상한과 저장소 최상위 폴더에 있는 검증 프로그램을 설명한다. 최상위 폴더의 [CITATION.cff](CITATION.cff)와 DOI [10.83249/ysz6-nk09](https://doi.org/10.83249/ysz6-nk09)는 이 논문에 해당한다. [v1.0.1 릴리스](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.1)도 그대로 열람할 수 있다.

[논문 PDF](DecimalSuffixes-v1.0.1.pdf) · [LaTeX 원본](DecimalSuffixes-v1.0.1.tex) · [한국어 해설](Guide-ko.md) · [검증 기록](verification.txt) · [릴리스 목록](https://github.com/oathis/decimal-suffixes/releases)

**원고 v1.0.1 · 2026년 12월 27일**

모든 양의 정수 $n$에 대해, 비어 있지 않은 모든 접미사의 값이 소수인 $n$자리 십진 정수의 개수는 다음 부등식을 만족한다.

$$
P(n) \le 4 \left(\frac{45397}{10000}\right)^{n-1}.
$$

이 증명은 숫자 0을 허용한다. Lean 4에서 유한한 경우를 검사하는 두 계산을 컴파일해 실행한다. C와 Python으로 각각 별도로 구현한 프로그램으로도 수치 계산을 재현할 수 있다. 아래에 [빌드 준비 사항](#빌드-준비-사항)과 [Lean 증명이 의존하는 가정](#lean-증명이-의존하는-가정)을 정리했다.

선행연구의 출처와 접미사의 자릿수별 개수에 관한 등식은 [개정 내역](CHANGES.md)을 참조한다. [alphaXiv의 프리프린트](https://www.alphaxiv.org/abs/2612.decimal-left-truncatable-primes-zero)와 [첫 릴리스](https://github.com/oathis/decimal-suffixes/releases/tag/v1.0.0)에서 공개 이력을 확인할 수 있다. 증명 소스는 초판과 같다. 다시 검증한 결과는 `rebuild.txt`와 `python-check.txt`에 담았다. `verification.txt`에는 첫 릴리스의 PowerShell 실행 기록을 보존했다.

## 정리와 명제

양의 정수 $n$에 대해 $10^{n-1}\le x<10^n$인 정수 $x$를 생각하자. 이 중 모든 $1\le j\le n$에 대해 $x\bmod 10^j$가 소수인 정수의 개수를 $P(n)$으로 쓴다. 예를 들어 103에서 얻는 세 값은 3, 3, 103이다. 값이 같아도 접미사의 길이마다 조건을 검사한다. 원래 정수는 정확히 $n$자리여야 한다. Lean에서는 자연수를 사용하므로 초기 계산에서 해당 정수가 없는 경우인 $P(0)=0$도 증명한다.

1. **정리 1**은 `Main.lean`의 `LTP.decimal_bound`이다. 유리수로 정확하게 계산해 $P(n)\le4(45397/10000)^{n-1}$을 증명한다. `LTP.sharp_at_one`은 $P(1)=4$를 보인다. 지수를 이와 같이 두고 $n=1$을 포함하면 앞의 계수 4는 최적이다. 지수식의 밑까지 최적이라는 뜻은 아니다.
2. **명제 2**는 `Barrier.lean`의 `Block.endpoint_barrier`이다. 양의 정수 $m$을 임의로 택하면 10과 서로소인 모든 양의 정수 $Q$에 대해 $\Phi(Q,10^m)\ge6^m+1$을 증명한다. 여기서 $\Phi(Q,U)$는 연속된 정수 $h+1,\ldots,h+U$ 중 $Q$와 서로소인 정수의 개수를 $1\le h\le Q$에 걸쳐 최대로 한 값이다. 이 명제는 블록의 끝점만 검사하고 최악의 경우를 택하는 특정 방법의 한계를 보여 준다.
3. **체를 통과하는 경로 수**의 상한과 하한은 `LTP.sieve_bracket`에서 증명한다. $k\ge20$이면 각 상태 $0\le x<22309287$에서 $45395F_k(x)\le10000F_{k+1}(x)\le45397F_k(x)$가 성립한다. 이 경로에는 합성수도 포함되므로 왼쪽 부등식에서 실제 소수 개수의 하한을 얻을 수는 없다.

이 논문은 조건을 만족하는 정수가 무한히 많은지, 그 개수의 실제 성장률이 얼마인지를 결정하지 않는다. [Gómez-Pérez와 Shparlinski의 공개본](https://arxiv.org/abs/1609.05950v1)과 비교할 때는 링크한 판본의 정리 3.2를 기준으로 삼았다. Stephan의 그래프와의 비교, 숫자 0을 처리하는 방식, 체를 이용한 논증의 출처는 제2절과 제5절에 설명했다. 이 논문은 해당 결과를 최초로 얻었다고 주장하지 않는다.

## 연구 기여와 검토

김재식은 연구의 계기가 된 예를 제시하고 0을 허용하는 경우를 연구하기로 했다. 연구와 검증의 목표를 정하고 로컬 환경 구성을 조율했으며 선행연구와의 비교를 요청했다. OpenAI의 ChatGPT와 Codex 및 관련 AI 에이전트는 문헌을 조사하고 논증과 증명을 개발했다. 또한 Lean, C, Python 프로그램을 구현하고 검증을 실행했으며 원고를 작성하고 개정했다. 수치 계산은 서로 다른 알고리즘으로 교차 검증했다. 외부 연구자의 동료심사를 받았다는 보고는 없다.

## 인용 방법

연구 결과를 인용할 때는 [CITATION.cff](CITATION.cff)에 우선 인용 대상으로 지정된 원고를 인용한다.

> Kim, Jaesik. Counting decimal left-truncatable primes with zero digits allowed. Manuscript, version 1.0.1, 27 December 2026.

검증 소프트웨어는 별도로 인용한다.

> Kim, Jaesik. DecimalSuffixes — Lean proofs and verification programs. Version 1.0.1. Accompanying software.

원고의 날짜는 이 개정판의 날짜다. 배포 기록은 [GitHub 릴리스](https://github.com/oathis/decimal-suffixes/releases)에서 확인할 수 있다. 이 연구 원고는 학술지 동료심사를 거치지 않았다.

## 라이선스

- **원고와 문서**에 적용되는 [CC BY 4.0](LICENSE-DOCS.md)은 PDF, TeX, 안내서, 인용 메타데이터와 검증 보고서를 포함한다.
- **증명과 소프트웨어**에 적용되는 [MIT 라이선스](LICENSE)는 Lean 파일, C와 Python 코드, PowerShell 스크립트와 빌드 설정을 포함한다.

각 라이선스는 저자가 허락할 수 있는 권리 범위에서 적용된다. 외부 의존성에는 각 배포자가 정한 조건이 그대로 적용된다.

## 빌드 준비 사항

검증에 사용한 환경은 64비트 Windows, Lean **4.37.1**(커밋 `6be762c4573d467cf3159beda61a8e74cc269a36`), Mathlib **v4.37.1**, PowerShell 7.7.0, Python 3.11.14, NumPy 2.3.5다. 배포 자료에는 빌드 도구와 실행 바이너리가 들어 있지 않다. 해당 버전의 Mathlib 소스와 컴파일된 의존성이 이미 있다면 그대로 사용할 수 있다. 증명은 Mathlib 모듈 네 개와 그 의존성을 불러온다.

처음 설치한다면 Lean 4.37.1과 Lake를 설정한다. Mathlib 폴더와 프로젝트 폴더가 나란히 놓이도록 **프로젝트의 압축을 푼 폴더의 상위 폴더**에서 아래 명령을 실행한다. 설치 과정에서 네트워크 연결이 필요할 수 있다.

```sh
git clone --branch v4.37.1 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4-4.37.1
cd mathlib4-4.37.1
lake build Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Finset.Card Mathlib.Data.Finset.Range Mathlib.Algebra.BigOperators.Group.Finset.Basic
```

이후 명령은 압축을 푼 프로젝트 소스 폴더로 이동한 뒤 실행한다. 빌드 과정에서는 로컬 Mathlib 파일을 직접 사용하며 패키지를 내려받지 않는다. 여유 메모리를 수 GB 확보하고, 메모리가 적은 컴퓨터에서는 여러 빌드를 동시에 실행하지 않도록 한다.

### Windows PowerShell

기본 설정에서는 `lean-4.37.1-windows`와 `mathlib4-4.37.1` 폴더가 압축을 푼 프로젝트 폴더와 같은 상위 폴더에 있어야 한다. 이 경우 프로젝트 폴더에서 `.\Verify.ps1`을 실행한다. 경로를 직접 지정하려면 다음과 같이 실행한다.

```powershell
.\Verify.ps1 -LeanHome 'C:\LeanLab\lean-4.37.1-windows' -MathlibHome 'C:\LeanLab\mathlib4-4.37.1'
```

스크립트는 새 `.build-*` 폴더를 만들고, 네이티브 계산 속도를 높이기 위해 Lean이 로컬에서 생성한 C 모듈 두 개를 컴파일한다. 이어 두 유한 검사를 다시 빌드하고 정리의 타입과 사용된 공리를 출력한다. 독립적인 C 검증기를 실행한 뒤 `leanchecker`로 프로젝트의 모듈 13개를 다시 검사한다. 오류가 발생하면 실행을 중단한다. 마지막 출력 줄을 `verification.txt`와 대조한다. C 검증기도 모듈 재검사 전에 자체 검사 결과인 `PASS`를 출력한다. 스크립트는 새 빌드 폴더를 남겨 두고 종료 시 프로세스의 환경 설정을 원래대로 복원한다.

### Python으로 빌드하기

빌드 스크립트는 Python 3.10 이상에서 표준 라이브러리만 사용한다. 설치한 Lean의 최상위 폴더를 지정하거나 `PATH`에 있는 해당 버전의 `lean`을 사용한다. 이 스크립트는 임시 폴더에서 작업한다. `--lean-home`으로 지정한 위치에 실행 파일이 없으면 실행을 중단한다. 아래 명령은 PowerShell과 같은 검사를 수행하도록 `--replay`를 포함한다. 실행 결과는 `rebuild.txt`에서 확인할 수 있다.

```sh
python Rebuild.py --mathlib ../mathlib4-4.37.1 --lean-home ../lean-4.37.1-windows --replay
```

두 빌드 스크립트 모두 Windows에서 시험했다. Python 스크립트는 운영체제에 따라 공유 라이브러리의 확장자를 선택한다. Linux와 macOS에서는 시험하지 않았다. 빌드 중에는 로컬에서 컴파일한 코드를 실행하므로 사용 전에 소스를 검토한다.

## 독립적인 산술 검증

두 빌드 스크립트 모두 C 검증기를 실행한다. Python 산술 검증기는 별도로 실행한다. 두 검증기는 수학적으로 같은 점화식을 서로 다른 순서로 계산한다. 어느 프로그램의 출력도 Lean에 입력하지 않는다.

- **C11** 구현은 이동 창을 사용하고 짧은 접미사는 에라토스테네스의 체로 검사한다. 거듭제곱을 정확하게 계산하기 위해 큰 정수를 10,000진법의 자릿값 단위로 나누어 저장한다. `Verify.ps1`과 `Rebuild.py` 모두 이 검증기를 실행한다. 표준 C 컴파일러로 검증기만 빌드할 때는 Lean을 설치할 필요가 없다.
- **Python** 구현은 10의 역원을 구하지 않고 원래 자릿값에 따른 이동을 역순으로 계산한다. 명제 2에 쓰이는 유한 곱도 검사한다. `--small` 모드는 Python만 있으면 되며 전체 나머지 계산을 생략한다. 전체 검증에는 NumPy가 필요하고 소규모 검사도 포함된다. 실행 기록은 `python-check.txt`에 있다.

```sh
cc -std=c11 -O3 CompactCheck.c -o CompactCheck
./CompactCheck
python check_45397.py --small
python check_45397.py
```

| 검증 항목 | 예상 결과 |
|---|---:|
| 가역인 나머지 상태 수 | 9,123,840 |
| 다섯 자리 가중치 합 | 1,278 |
| 20단계의 최댓값 | 26,007,401,939,707 |
| 21단계의 최댓값 | 118,061,919,331,711 |
| 가역인 상태에서 $10000F_{21}-45395F_{20}$의 최솟값 | 473,072,620,360 |
| 가역인 상태에서 $45397F_{20}-10000F_{21}$의 최솟값 | 1,231,065,406,517 |

가역이 아닌 상태에서는 두 차가 모두 0이다. C 검증기는 최솟값을 주는 나머지들을 출력하고 Python 검증기는 최솟값을 독립적으로 확인한다. 두 검증기 모두 $P(5)=417$을 얻는다. Lean은 증명에 필요한 부등식과 $P(0)$부터 $P(4)$까지의 값, 가중치의 합을 확인한다. 극값에 도달하는 위치와 417이라는 별도의 집계값은 Lean 검증 범위에 포함되지 않는다.

## Lean 증명이 의존하는 가정

| 모듈 | 역할 |
|---|---|
| `Defs`, `Counting`, `Residue` | 십진 접미사, 확장 방법의 수, 정규화한 나머지 상태 |
| `Checker`, `Sound` | 실행 가능한 점화식, 모든 상태의 검사, 임의의 길이에 대한 귀납 증명 |
| `Reduction`, `Sharp` | 값이 23 이하인 접미사의 처리, 다섯 자리 가중치, 초기 개수 |
| `Finite` | 나머지 상태별 부등식을 검증하기 위한 네이티브 계산 |
| `MathBridge`, `Main` | Mathlib의 `Nat.Prime`과 `Finset.card`, 유리수 부등식과 체를 이용한 경계 |
| `Greedy`, `ProductBound`, `Barrier` | 앞서 제외한 경우를 그대로 유지하는 이동, 소수의 곱에 대한 경계, 끝점 검사에 관한 명제 |

명제 2, Mathlib의 소수 판정 조건과의 동치, 귀납 보조정리 `LTP.F_bound_of_check`는 `propext`, `Classical.choice`, `Quot.sound`만 사용한다. 정리 1은 여기에 더해 `Sharp.lean`과 `Finite.lean`에서 `native_decide`로 확인한 두 사실에 의존한다. 이 두 계산에서는 컴파일러, 생성된 코드, 네이티브 런타임과 실행 환경이 정확하게 작동한다고 가정한다. Lean 커널로 증명을 다시 검사해도 이 의존성은 남는다.

이 프로젝트에는 직접 추가한 공리나 증명 없이 받아들인 목표, 외부에서 계산해 가져온 정답표가 없다. 상세 검증 기록은 `verification.txt`에 있다. 제4절에 추가한 누적 개수 등식, 점근적 성질에 관한 논의, 제2절의 자릿수에 관한 조건부 논증, 제5절의 해석적 비교, 선행연구와의 비교는 Lean으로 형식화한 명제의 범위 밖에 있다.

## 원고와 파일 무결성

LaTeX 소스는 표준 패키지 `geometry`, `amsmath`, `amssymb`, `xcolor` 외에 별도 파일을 요구하지 않는다. PDF는 Tectonic으로 만들었다. 로컬 TeX 환경에서 수식 번호 참조를 반영하려면 XeLaTeX으로 두 번 컴파일한다.

최상위 폴더의 `SHA256SUMS`에는 목록 자체를 제외한 최상위 파일들과 두 후속 논문의 체크섬 목록인 `papers/SHA256SUMS`의 해시가 들어 있다. `papers` 폴더 안의 파일은 그 폴더에서 별도로 검사한다. 체크섬으로 배포 파일의 변경 여부를 확인할 수 있다. 로컬 체크섬만으로는 저자나 연구의 선취권을 입증할 수 없다.

---

이 연구는 ‘이음’이라는 이름의 ChatGPT 어시스턴트와 함께 작업했다.
