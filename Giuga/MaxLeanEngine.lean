module

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Zero-Mathlib Pure-Kernel Engine for 100% Unconditional Giuga Certificates (`Giuga.MaxLeanEngine`)

Self-contained zero-Mathlib (`Init`-only) computational definitions evaluated by pure
definitional reduction (`rfl`, zero `native_decide`, zero custom axioms) in the Lean 4 kernel:
- 103-prime GMP bitmask sieve up to `325,078` (`sieveComp325078`, `survMaskPrefix`);
- 6-term fixed-point integer logarithm lower bound (`twiceAtanh6`, `logLowerWithExp`, `bitLenBase`)
  at scale `Q_CRIT = 10^8`;
- 4-ary MSB-first radix trie (`Trie4`) with pointwise addition (`Trie4.merge`), total weight
  (`Trie4.sumA`, `Trie4.sumB`), and combined mask + capacity verifier (`Trie4.checkCap`);
- Strict-capacity leaf/core decomposition (`LeafRes`, `evalLeaf`, `evalCore`, `checkEasyLeaf`,
  `checkCritLeaf`) verifying all 5 leaves of the complete adaptive partition of normal odd prime sets:
  - `L1` (`{3}`, `p_d = 5`, `C = 92,000`, `|P| ≥ 9,086`)
  - `L2` (`∅`, `p_d = 7`, `C = 87,000`, `|P| ≥ 9,086`)
  - `L3` (`{5}`, `p_d = 13`, `C = 68,000`, `|P| ≥ 9,086`)
  - `L4` (`{5, 7}`, `p_d = 17`, `C = 97,000`, `|P| ≥ 9,086`)
  - `L5` (`{5, 7, 13}`, `p_d = 17`, `C = 325,078`, `|T| ≥ 8,132`, `N > 10^40732`, Route (a) `N > 10^40747`).
-/

@[expose] public section

namespace Giuga.MaxLean

/-- Fixed-point scale `Q = 10^5` for the four non-critical count leaves `L1..L4`. -/
def Q_EASY : Nat := 100000

/-- Fixed-point scale `Q = 10^8` for the critical count & logarithm leaf `L5 = {5, 7, 13}`. -/
def Q_CRIT : Nat := 100000000

/-- Verified lower bound `69,314,712 / 10^8 ≤ Real.log 2`. -/
def LOG2_LOWER_CRIT : Nat := 69314712

/-- Verified upper bound `Real.log 10 ≤ 230,258,510 / 10^8`. -/
def LOG10_UPPER_CRIT : Nat := 230258510

/-- Critical leaf cutoff `C = 325,078`. -/
def CUTOFF_CRIT : Nat := 325078

/-- Scaled critical Refinement-2 multiplier `μ * Q_CRIT`. -/
def MU_CRIT : Nat := 25786447516009

/-- Scaled critical Refinement-2 multiplier `ν * Q_CRIT` (`⌈μ/C⌉ + ν ≤ logLower(C)`). -/
def NU_CRIT : Nat := 1189858053

/-- Periodic bitmask `((2^(q*m) - 1) / (2^q - 1))` with `1`-bits at `0, q, …, (m-1)q`. -/
def periodicMaskML (q m : Nat) : Nat :=
  ((1 <<< (q * m)) - 1) / ((1 <<< q) - 1)

/-- The 103 odd primes `≤ 569` (`569^2 = 323,761 < 325,078 < 571^2 = 326,041`). -/
def smallOddPrimes103 : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
   163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421,
   431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509,
   521, 523, 541, 547, 557, 563, 569]

/-- Composite bitmask of odd composites `< 325,078` (`k ≤ 162,538`). -/
def sieveComp325078 : Nat :=
  smallOddPrimes103.foldl
    (fun acc q => acc ||| ((periodicMaskML q (162540 / q + 1)) <<< ((q * q - 1) / 2))) 0

/-- Survivor bitmask of tail primes `p = 2*k + 1` with `loK ≤ k < hiK` (`2*loK+1 ≤ p < 2*hiK+1`)
not conflicting with the selected prefix primes in `{3, 5, 7, 13}`. -/
def survMaskPrefix (loK hiK : Nat) (k3 k5 k7 k13 : Bool) : Nat :=
  let full := ((1 <<< (hiK - loK)) - 1) <<< loK
  let kill3 := if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0
  let kill5 := if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0
  let kill7 := if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0
  let kill13 := if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0
  let kill := sieveComp325078 ||| kill3 ||| kill5 ||| kill7 ||| kill13
  (full ||| kill) ^^^ kill

/-- Fixed-point 6-term integer lower bound for `Q_CRIT * 2 * atanh(a / b)`. -/
def twiceAtanh6 (a b : Nat) : Nat :=
  let p0 := (a * Q_CRIT) / b
  let sq := (p0 * p0) / Q_CRIT
  let p1 := (p0 * sq) / Q_CRIT
  let p2 := (p1 * sq) / Q_CRIT
  let p3 := (p2 * sq) / Q_CRIT
  let p4 := (p3 * sq) / Q_CRIT
  let p5 := (p4 * sq) / Q_CRIT
  2 * p0 + (2 * p1) / 3 + (2 * p2) / 5 + (2 * p3) / 7 + (2 * p4) / 9 + (2 * p5) / 11

/-- Fixed-point integer lower bound for `Q_CRIT * Real.log p` given `base = 2^e ≤ p`. -/
def logLowerWithExp (e base p : Nat) : Nat :=
  e * LOG2_LOWER_CRIT + twiceAtanh6 (p - base) (p + base)

/-- Binary-search decomposition `(e, 2^e)` with `2^e ≤ p` for `16 ≤ p < 524,288`. -/
def bitLenBase (p : Nat) : Nat × Nat :=
  if Nat.blt p 64 then
    if Nat.blt p 32 then (4, 16) else (5, 32)
  else if Nat.blt p 4096 then
    if Nat.blt p 512 then
      if Nat.blt p 128 then (6, 64) else if Nat.blt p 256 then (7, 128) else (8, 256)
    else
      if Nat.blt p 1024 then (9, 512) else if Nat.blt p 2048 then (10, 1024) else (11, 2048)
  else if Nat.blt p 65536 then
    if Nat.blt p 16384 then
      if Nat.blt p 8192 then (12, 4096) else (13, 8192)
    else
      if Nat.blt p 32768 then (14, 16384) else (15, 32768)
  else
    if Nat.blt p 131072 then (16, 65536) else if Nat.blt p 262144 then (17, 131072) else (18, 262144)

/-- Scaled count vertex weight `⌈C * Q / p⌉ - Q`. -/
def wCount (C Q p : Nat) : Nat :=
  (C * Q + p - 1) / p - Q

/-- Critical leaf count weight `wA(p)`. -/
def wCritA (p : Nat) : Nat :=
  wCount CUTOFF_CRIT Q_CRIT p

/-- Critical leaf size weight `wB(p) = (⌈MU/p⌉ + NU - logLower(p))_+`. -/
def wCritB (p : Nat) : Nat :=
  let eb := bitLenBase p
  (MU_CRIT + p - 1) / p + NU_CRIT - logLowerWithExp eb.1 eb.2 p

/-- Binary divide-and-conquer sum of `f (2 * k + 1)` over set bits of `mask` in `[lo, lo + 2^d)`. -/
def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, mask => if (mask &&& 1) == 1 then f (2 * lo + 1) else 0
  | d + 1, lo, mask =>
    if mask == 0 then 0
    else
      let half := 1 <<< d
      sumPow2 f d lo (mask &&& ((1 <<< half) - 1)) +
        sumPow2 f d (lo + half) (mask >>> half)

/-- 4-ary MSB-first radix trie mapping `2*d`-bit keys to nonnegative `(a, b)` pairs. -/
inductive Trie4 : Type
  | zero : Trie4
  | leaf : Nat → Nat → Trie4
  | node : Trie4 → Trie4 → Trie4 → Trie4 → Trie4

/-- Singleton depth-`d` `Trie4` holding `(a, b)` at `idx` (`idx < 4^d`). -/
def Trie4.singleton : Nat → Nat → Nat → Nat → Trie4
  | 0, _, a, b => .leaf a b
  | d + 1, idx, a, b =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    let sub := Trie4.singleton d rem a b
    if q == 0 then .node sub .zero .zero .zero
    else if q == 1 then .node .zero sub .zero .zero
    else if q == 2 then .node .zero .zero sub .zero
    else .node .zero .zero .zero sub

/-- Pointwise addition of two `Trie4`s. -/
def Trie4.merge : Trie4 → Trie4 → Trie4
  | .zero, t => t
  | t, .zero => t
  | .leaf a1 b1, .leaf a2 b2 => .leaf (a1 + a2) (b1 + b2)
  | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
    .node (Trie4.merge c0 d0) (Trie4.merge c1 d1) (Trie4.merge c2 d2) (Trie4.merge c3 d3)
  | _, _ => .zero

/-- Lookup `a`-component at index `idx` in a depth-`d` `Trie4`. -/
def Trie4.getA : Nat → Trie4 → Nat → Nat
  | _, .zero, _ => 0
  | 0, .leaf a _, _ => a
  | 0, .node _ _ _ _, _ => 0
  | _ + 1, .leaf _ _, _ => 0
  | d + 1, .node c0 c1 c2 c3, idx =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    if q == 0 then Trie4.getA d c0 rem
    else if q == 1 then Trie4.getA d c1 rem
    else if q == 2 then Trie4.getA d c2 rem
    else Trie4.getA d c3 rem

/-- Lookup `b`-component at index `idx` in a depth-`d` `Trie4`. -/
def Trie4.getB : Nat → Trie4 → Nat → Nat
  | _, .zero, _ => 0
  | 0, .leaf _ b, _ => b
  | 0, .node _ _ _ _, _ => 0
  | _ + 1, .leaf _ _, _ => 0
  | d + 1, .node c0 c1 c2 c3, idx =>
    let sh := 2 * d
    let q := idx >>> sh
    let rem := idx &&& ((1 <<< sh) - 1)
    if q == 0 then Trie4.getB d c0 rem
    else if q == 1 then Trie4.getB d c1 rem
    else if q == 2 then Trie4.getB d c2 rem
    else Trie4.getB d c3 rem

/-- Total of all `a`-values stored in a `Trie4`. -/
def Trie4.sumA : Trie4 → Nat
  | .zero => 0
  | .leaf a _ => a
  | .node c0 c1 c2 c3 => Trie4.sumA c0 + Trie4.sumA c1 + Trie4.sumA c2 + Trie4.sumA c3

/-- Total of all `b`-values stored in a `Trie4`. -/
def Trie4.sumB : Trie4 → Nat
  | .zero => 0
  | .leaf _ b => b
  | .node c0 c1 c2 c3 => Trie4.sumB c0 + Trie4.sumB c1 + Trie4.sumB c2 + Trie4.sumB c3

/-- Checks simultaneously that a depth-`d` `Trie4` is well-formed, every `.leaf` lies at an index
with bit set in `allowMask`, and every `.leaf a b` satisfies `a ≤ wA (2*k+1)` and `b ≤ wB (2*k+1)`. -/
def Trie4.checkCap (wA wB : Nat → Nat) : Nat → Nat → Nat → Trie4 → Bool
  | 0, lo, allowMask, .zero => true
  | 0, lo, allowMask, .leaf a b =>
    let p := 2 * lo + 1
    ((allowMask &&& 1) == 1) && Nat.ble a (wA p) && Nat.ble b (wB p)
  | 0, _, _, .node _ _ _ _ => false
  | _ + 1, _, _, .zero => true
  | _ + 1, _, _, .leaf _ _ => false
  | d + 1, lo, allowMask, .node c0 c1 c2 c3 =>
    let step := 1 <<< (2 * d)
    let msk := (1 <<< step) - 1
    let m0 := allowMask &&& msk
    let r1 := allowMask >>> step
    let m1 := r1 &&& msk
    let r2 := r1 >>> step
    let m2 := r2 &&& msk
    let m3 := r2 >>> step
    Trie4.checkCap wA wB d lo m0 c0 &&
    Trie4.checkCap wA wB d (lo + step) m1 c1 &&
    Trie4.checkCap wA wB d (lo + 2 * step) m2 c2 &&
    Trie4.checkCap wA wB d (lo + 3 * step) m3 c3

/-- Boundary-merging accumulator for leaf edges `(q, r, a, b)` sorted ascending by `q`. -/
structure LeafRes where
  rMask : Nat
  qFirst : Nat
  qLast : Nat
  firstA : Nat
  firstB : Nat
  lastA : Nat
  lastB : Nat
  midTrie : Trie4
  sumA : Nat
  sumB : Nat
  ok : Bool

/-- Materializes the `q`-incidence trie represented by a `LeafRes` at trie depth `td`. -/
def LeafRes.toTrie (td : Nat) (s : LeafRes) : Trie4 :=
  let t1 := Trie4.merge (Trie4.singleton td s.qFirst s.firstA s.firstB) s.midTrie
  if s.qFirst == s.qLast then t1
  else Trie4.merge t1 (Trie4.singleton td s.qLast s.lastA s.lastB)

/-- Disjoint boundary-merge of two adjacent `LeafRes` chunks at trie depth `td`. -/
def LeafRes.merge (td : Nat) (sL sR : LeafRes) : LeafRes :=
  let rOk := (sL.rMask &&& sR.rMask) == 0
  let rM := sL.rMask ||| sR.rMask
  let sA := sL.sumA + sR.sumA
  let sB := sL.sumB + sR.sumB
  let baseOk := sL.ok && sR.ok && rOk
  if sL.qLast == sR.qFirst then
    if sL.qFirst == sL.qLast then
      if sR.qFirst == sR.qLast then
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA + sR.firstA, sL.firstB + sR.firstB,
         0, 0, .zero, sA, sB, baseOk⟩
      else
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA + sR.firstA, sL.firstB + sR.firstB,
         sR.lastA, sR.lastB, sR.midTrie, sA, sB, baseOk⟩
    else
      if sR.qFirst == sR.qLast then
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB,
         sL.lastA + sR.firstA, sL.lastB + sR.firstB, sL.midTrie, sA, sB, baseOk⟩
      else
        let mid := Trie4.merge (Trie4.merge sL.midTrie
          (Trie4.singleton td sL.qLast (sL.lastA + sR.firstA) (sL.lastB + sR.firstB))) sR.midTrie
        ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB,
         sR.lastA, sR.lastB, mid, sA, sB, baseOk⟩
  else if Nat.blt sL.qLast sR.qFirst then
    let tL := if sL.qFirst == sL.qLast then .zero
              else Trie4.merge sL.midTrie (Trie4.singleton td sL.qLast sL.lastA sL.lastB)
    let tR := if sR.qFirst == sR.qLast then .zero
              else Trie4.merge (Trie4.singleton td sR.qFirst sR.firstA sR.firstB) sR.midTrie
    let lA := if sR.qFirst == sR.qLast then sR.firstA else sR.lastA
    let lB := if sR.qFirst == sR.qLast then sR.firstB else sR.lastB
    ⟨rM, sL.qFirst, sR.qLast, sL.firstA, sL.firstB, lA, lB, Trie4.merge tL tR, sA, sB, baseOk⟩
  else
    ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩

/-- Accumulator for core edges inserted directly into a depth-`td` `Trie4`. -/
structure CoreRes where
  trie : Trie4
  sumA : Nat
  sumB : Nat
  ok : Bool

/-- Evaluates `cnt` (`1 ≤ cnt ≤ 2^d`) packed 64-bit leaf edges `(qk:16 | rk:16 | a:32)` for easy
leaves (`td = 8`, `Q_EASY = 10^5`). -/
def evalLeafEasy (C loK hiK : Nat) : Nat → Nat → Nat → LeafRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let qk := words &&& 0xFFFF
      let rk := (words >>> 16) &&& 0xFFFF
      let a := (words >>> 32) &&& 0xFFFFFFFF
      let q := 2 * qk + 1
      let r := 2 * rk + 1
      let ok := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK &&
        ((2 * rk) % q == 0) && Nat.ble a (wCount C Q_EASY r)
      ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalLeafEasy C loK hiK d cnt words
      else
        let shift := 64 * half
        let sL := evalLeafEasy C loK hiK d half (words &&& ((1 <<< shift) - 1))
        let sR := evalLeafEasy C loK hiK d (cnt - half) (words >>> shift)
        LeafRes.merge 8 sL sR

/-- Evaluates `cnt` packed 64-bit core edges `(qk:16 | rk:16 | a:32)` for easy leaves (`td = 8`). -/
def evalCoreEasy (loK hiK : Nat) : Nat → Nat → Nat → CoreRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let qk := words &&& 0xFFFF
      let rk := (words >>> 16) &&& 0xFFFF
      let a := (words >>> 32) &&& 0xFFFFFFFF
      let q := 2 * qk + 1
      let ok := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK && ((2 * rk) % q == 0)
      ⟨Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0), a, 0, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalCoreEasy loK hiK d cnt words
      else
        let shift := 64 * half
        let sL := evalCoreEasy loK hiK d half (words &&& ((1 <<< shift) - 1))
        let sR := evalCoreEasy loK hiK d (cnt - half) (words >>> shift)
        ⟨Trie4.merge sL.trie sR.trie, sL.sumA + sR.sumA, 0, sL.ok && sR.ok⟩

/-- Pure-kernel verifier for an easy count leaf (`hiK ≤ 65,536`, `Q_EASY = 10^5`).
Checks `targetK * Q_EASY + sumW ≤ C * needLo + (leafSum + coreSum)`, certifying `targetK + 1 ≤ |T|`. -/
def checkEasyLeaf (C loK hiK : Nat) (k3 k5 k7 k13 : Bool)
    (leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK : Nat) : Bool :=
  let surv := survMaskPrefix loK hiK k3 k5 k7 k13
  let sumW := sumPow2 (wCount C Q_EASY) 16 0 surv
  let lRes := evalLeafEasy C loK hiK leafD leafCnt leafPacked
  let cRes := evalCoreEasy loK hiK coreD coreCnt corePacked
  let rSub := (lRes.rMask &&& surv) == lRes.rMask
  let allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  let comb := Trie4.merge (lRes.toTrie 8) cRes.trie
  let capOk := Trie4.checkCap (wCount C Q_EASY) (fun _ => 0) 8 0 allow comb
  let boundOk := Nat.ble (targetK * Q_EASY + sumW) (C * needLo + lRes.sumA + cRes.sumA)
  lRes.ok && cRes.ok && rSub && capOk && boundOk

/-- Evaluates `cnt` (`1 ≤ cnt ≤ 2^d`) packed 128-bit leaf edges `(qk:18 | rk:18 | a:46 | b:46)`
for the critical leaf `L5 = {5, 7, 13}` (`td = 9`, `Q_CRIT = 10^8`). -/
def evalLeafCrit : Nat → Nat → Nat → LeafRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let qk := words &&& 0x3FFFF
      let rk := (words >>> 18) &&& 0x3FFFF
      let a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      let b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      let q := 2 * qk + 1
      let r := 2 * rk + 1
      let ok := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 &&
        ((2 * rk) % q == 0) && Nat.ble a (wCritA r) && Nat.ble b (wCritB r)
      ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨0, 0, 0, 0, 0, 0, 0, .zero, 0, 0, false⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalLeafCrit d cnt words
      else
        let shift := 128 * half
        let sL := evalLeafCrit d half (words &&& ((1 <<< shift) - 1))
        let sR := evalLeafCrit d (cnt - half) (words >>> shift)
        LeafRes.merge 9 sL sR

/-- Evaluates `cnt` packed 128-bit core edges `(qk:18 | rk:18 | a:46 | b:46)` for `L5` (`td = 9`). -/
def evalCoreCrit : Nat → Nat → Nat → CoreRes
  | 0, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let qk := words &&& 0x3FFFF
      let rk := (words >>> 18) &&& 0x3FFFF
      let a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      let b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      let q := 2 * qk + 1
      let ok := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 && ((2 * rk) % q == 0)
      ⟨Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b), a, b, ok⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨.zero, 0, 0, true⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalCoreCrit d cnt words
      else
        let shift := 128 * half
        let sL := evalCoreCrit d half (words &&& ((1 <<< shift) - 1))
        let sR := evalCoreCrit d (cnt - half) (words >>> shift)
        ⟨Trie4.merge sL.trie sR.trie, sL.sumA + sR.sumA, sL.sumB + sR.sumB, sL.ok && sR.ok⟩

/-- Pure-kernel verifier for the critical leaf `L5 = {5, 7, 13}` (`C = 325,078`, `Q_CRIT = 10^8`).
Restricted to a normal odd prime set `P` lying in leaf `L5` (`P ∩ {p < 17} = {5, 7, 13}`) with
reciprocal sum `∑_{p ∈ P} 1 / p > 1` (and tail `T = P \ {5, 7, 13}`), the certificate simultaneously
checks:
- `8,132 ≤ |T|` (hence `8,135 ≤ |P|` in leaf `L5`),
- `40,732 * log 10 < log N(P)` (hence `10 ^ 40732 < N(P)` in leaf `L5`),
- `40,747 * log 10 < log N(P)` under the Route (a) lift `|T| ≥ 8,135` (hence `10 ^ 40747 < N(P)` in leaf `L5`),
- `μ / C + ν ≤ log C` at the cutoff `C = 325,078`.
The corresponding global normal-set and Giuga-counterexample bounds follow from the five-leaf
partition argument and counterexample reductions in `Giuga/MaxLean.lean`. -/
def checkCritLeaf (leafD leafCnt leafPacked coreD coreCnt corePacked : Nat) : Bool :=
  let surv := survMaskPrefix 8 162539 false true true true
  let sumWA := sumPow2 wCritA 18 0 surv
  let sumWB := sumPow2 wCritB 18 0 surv
  let lRes := evalLeafCrit leafD leafCnt leafPacked
  let cRes := evalCoreCrit coreD coreCnt corePacked
  let rSub := (lRes.rMask &&& surv) == lRes.rMask
  let allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  let comb := Trie4.merge (lRes.toTrie 9) cRes.trie
  let capOk := Trie4.checkCap wCritA wCritB 9 0 allow comb
  let needLo := 58021978
  let totEA := lRes.sumA + cRes.sumA
  let totEB := lRes.sumB + cRes.sumB
  let okCount := Nat.ble (8131 * Q_CRIT + sumWA) (CUTOFF_CRIT * needLo + totEA)
  let logPref := logLowerWithExp 2 4 5 + logLowerWithExp 2 4 7 + logLowerWithExp 3 8 13
  let okRaw := Nat.blt (40732 * LOG10_UPPER_CRIT + sumWB)
    (logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * 8132 + totEB)
  let okFin := Nat.blt (40747 * LOG10_UPPER_CRIT + sumWB)
    (logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * 8135 + totEB)
  let okFC := Nat.ble ((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT + NU_CRIT)
    (logLowerWithExp 18 262144 CUTOFF_CRIT)
  lRes.ok && cRes.ok && rSub && capOk && okCount && okRaw && okFin && okFC

end Giuga.MaxLean
