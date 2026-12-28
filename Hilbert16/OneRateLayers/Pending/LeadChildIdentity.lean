import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerRoomOpen
import Hilbert16.OneRateLayers.Pending.LayerValueAnalytic
/-!
# The charge children of the leading band reassemble the charge series
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

/-- The prefix of the charge-`κ` child of the zero label at the leading band: `A₀ κ` at the leading node,
zero before it. -/
def layerLeadPrefix (A : PrimitiveFlagMap (.layer S C) D) (κ : ℕ) : Space ((layerLeadNode A).val + 1) :=
  fun l => if l.val = (layerLeadNode A).val then layerLeadCoeff A * κ else 0

section LeadChildTaylor

variable {p : ℕ}

private lemma lcListSumFinRange {r : ℕ} (f : Fin r → ℕ) :
    ((List.finRange r).map f).sum = ∑ i, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private lemma lcMultiIndexListCount {r : ℕ} (β : Fin r → ℕ) (t : Fin r) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [lcListSumFinRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_) (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private def lcSliceDirs {p n : ℕ} (word : List (Fin p)) :
    Fin word.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (word.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem lcSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    lcSliceDirs (n := n) (i :: w) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [lcSliceDirs]

private theorem lcSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (w : List (Fin p)) :
    Fin.tail (lcSliceDirs (n := n) (i :: w)) = lcSliceDirs w := by
  funext r
  change lcSliceDirs (n := n) (i :: w) r.succ = lcSliceDirs (n := n) w r
  simp [lcSliceDirs]

private theorem lcProfileJetSlice {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (word : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    complexProfileJet word (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ word.length v (X, c) (lcSliceDirs word) := by
  induction word generalizing X with
  | nil =>
    simp [complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
    have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
      hroom.preimage (Continuous.prodMk continuous_id continuous_const)
    have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
      (hv (X, c) hX).contDiffAt
    have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
      hAt.differentiableAt_iteratedFDeriv
        (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
    have hev : complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
        fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (lcSliceDirs rest) := by
      filter_upwards [hopen.mem_nhds hX] with Z hZ
      exact ih hZ
    change fderiv ℂ (complexProfileJet rest (fun Z => v (Z, c))) X (Pi.single i 1) = _
    rw [hev.fderiv_eq]
    let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
      fun y => iteratedFDeriv ℂ rest.length v y (lcSliceDirs rest)
    have hg : DifferentiableAt ℂ g (X, c) :=
      hdiff.continuousMultilinear_apply_const (lcSliceDirs rest)
    have hincl : DifferentiableAt ℂ (fun Z : ComplexSpace p => (Z, c)) X := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq]
      exact ((ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).differentiableAt).add
        (differentiableAt_const _)
    have hmap : fderiv ℂ (fun Z : ComplexSpace p => (Z, c)) X =
        ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) := by
      have heq : (fun Z : ComplexSpace p => (Z, c)) =
          fun Z => ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n) Z +
            ((0 : ComplexSpace p), c) := by
        funext Z
        ext <;> simp [ContinuousLinearMap.inl_apply]
      rw [heq, fderiv_add_const]
      exact (ContinuousLinearMap.inl ℂ (ComplexSpace p) (ComplexSpace n)).hasFDerivAt.fderiv
    have hchain : fderiv ℂ (fun Z => g (Z, c)) X (Pi.single i (1 : ℂ)) =
        fderiv ℂ g (X, c) (Pi.single i (1 : ℂ), (0 : ComplexSpace n)) := by
      have hcomp := fderiv_comp (x := X) hg hincl
      rw [show (fun Z => g (Z, c)) = g ∘ fun Z => (Z, c) by rfl, hcomp]
      simp [ContinuousLinearMap.comp_apply, hmap, ContinuousLinearMap.inl_apply]
    have hsucc :=
      hdiff.iteratedFDeriv_succ_apply_left' (m := lcSliceDirs (n := n) (i :: rest))
    rw [lcSliceDirs_cons_zero, lcSliceDirs_cons_tail] at hsucc
    dsimp only [g] at hchain
    rw [hchain]
    exact hsucc.symm

theorem lcSmallTaylorSlice {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {y : (Fin p → ℂ) × ComplexSpace n} (hy : y ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v y β =
      complexProfileJet (multiIndexList β) (fun X => v (X, y.2)) y.1 /
        ∏ t, ((β t).factorial : ℂ) := by
  have hyeta : (y.1, y.2) = y := Prod.ext rfl rfl
  have h := lcProfileJetSlice hroom hv y.2 (multiIndexList β) (hyeta.symm ▸ hy)
  rw [smallTaylorCoeff, ← hyeta]
  unfold lcSliceDirs at h
  rw [← h]

/-- A derivative along a direction in which the function is constant vanishes. -/
private lemma lcFderivAlong {g : ComplexSpace p → ℂ} {X v : ComplexSpace p} {c : ℂ}
    (hg : DifferentiableAt ℂ g X) (φ : ℂ → ℂ) (hφ : ∀ s : ℂ, g (X + s • v) = φ s)
    (hφd : HasDerivAt φ c 0) : fderiv ℂ g X v = c := by
  have hline : HasDerivAt (fun s : ℂ => X + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add X
  have hd' : DifferentiableAt ℂ g (X + (0 : ℂ) • v) := by simpa using hg
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hline
  have hcomp : (g ∘ fun s : ℂ => X + s • v) = φ := funext hφ
  rw [hcomp] at h1
  have h3 := hφd.unique h1
  simpa using h3.symm

private lemma lcFderivInvariant {g : ComplexSpace p → ℂ} {v : ComplexSpace p}
    (h : ∀ (X : ComplexSpace p) (s : ℂ), g (X + s • v) = g X) (X : ComplexSpace p) :
    fderiv ℂ g X v = 0 := by
  by_cases hd : DifferentiableAt ℂ g X
  · exact lcFderivAlong hd (fun _ => g X) (fun s => h X s) (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

private lemma lcFderivTranslate {H : ComplexSpace p → ℂ} {v : ComplexSpace p}
    (h : ∀ (Y : ComplexSpace p) (s : ℂ), H (Y + s • v) = H Y) (s : ℂ) (X : ComplexSpace p) :
    fderiv ℂ H (X + s • v) = fderiv ℂ H X := by
  have hfun : (fun Y : ComplexSpace p => H (Y + s • v)) = H := funext fun Y => h Y s
  have := fderiv_comp_add_right (𝕜 := ℂ) (f := H) (x := X) (s • v)
  rw [hfun] at this
  exact this.symm

private lemma lcCpjInvariant {g : ComplexSpace p → ℂ} {v : ComplexSpace p}
    (h : ∀ (X : ComplexSpace p) (s : ℂ), g (X + s • v) = g X) (L : List (Fin p)) :
    ∀ (X : ComplexSpace p) (s : ℂ), complexProfileJet L g (X + s • v) = complexProfileJet L g X := by
  induction L with
  | nil => intro X s; exact h X s
  | cons i L ih =>
      intro X s
      show fderiv ℂ (complexProfileJet L g) (X + s • v) (Pi.single i 1) =
        fderiv ℂ (complexProfileJet L g) X (Pi.single i 1)
      rw [lcFderivTranslate (fun Y t => ih Y t) s X]

private lemma lcCpjZero {g : ComplexSpace p → ℂ} {u : Fin p}
    (h : ∀ (X : ComplexSpace p) (s : ℂ), g (X + s • Pi.single u 1) = g X) (L : List (Fin p))
    (hu : u ∈ L) : ∀ X : ComplexSpace p, complexProfileJet L g X = 0 := by
  induction L with
  | nil => intro X; simp at hu
  | cons i L ih =>
      intro X
      show fderiv ℂ (complexProfileJet L g) X (Pi.single i 1) = 0
      by_cases hi : i = u
      · subst hi
        exact lcFderivInvariant (lcCpjInvariant h L) X
      · have hL : u ∈ L := by
          rcases List.mem_cons.mp hu with h1 | h1
          · exact absurd h1.symm hi
          · exact h1
        have hfun : complexProfileJet L g = fun _ => 0 := funext (ih hL)
        rw [hfun]
        simp

private lemma lcCpjZeroFun (L : List (Fin p)) :
    complexProfileJet L (fun _ : ComplexSpace p => (0 : ℂ)) = fun _ => 0 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
      funext X
      show fderiv ℂ (complexProfileJet L (fun _ : ComplexSpace p => (0 : ℂ))) X (Pi.single i 1) = 0
      rw [ih]
      simp

private lemma lcCpjSum {U : Set (ComplexSpace p)} (hU : IsOpen U) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ComplexSpace p → ℂ) (L : List (Fin p)) :
    (∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) → ∀ X ∈ U,
      complexProfileJet L (fun Y => ∑ i ∈ s, f i Y) X = ∑ i ∈ s, complexProfileJet L (f i) X := by
  refine Finset.induction_on s ?_ ?_
  · intro _ X _
    simp only [Finset.sum_empty]
    rw [lcCpjZeroFun L]
  · intro a s ha ih hf X hX
    have hfa : AnalyticOnNhd ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hSan : AnalyticOnNhd ℂ (fun Y => ∑ i ∈ s, f i Y) U :=
      fun Y hY => Finset.analyticAt_fun_sum s (fun i hi => hfs i hi Y hY)
    have key : complexProfileJet L (fun Y => f a Y + ∑ i ∈ s, f i Y) X =
        complexProfileJet L (f a) X + complexProfileJet L (fun Y => ∑ i ∈ s, f i Y) X :=
      Hilbert16.AdditivePrimitives.complexProfileJet_add hU hfa hSan L X hX
    simp only [Finset.sum_insert ha]
    rw [key, ih hfs X hX]

/-- The derivative in the first distinguished direction of `c * Y i0 ^ A * Y i1 ^ B * H Y`, where `H`
is invariant along both directions. -/
private lemma lcDerivI0 {X : ComplexSpace p} {i0 i1 : Fin p} (hne : i0 ≠ i1)
    {H : ComplexSpace p → ℂ} (hHd : DifferentiableAt ℂ H X)
    (hinv0 : ∀ (Z : ComplexSpace p) (s : ℂ), H (Z + s • Pi.single i0 1) = H Z) (c : ℂ) (A B : ℕ) :
    fderiv ℂ (fun Y : ComplexSpace p => c * Y i0 ^ A * Y i1 ^ B * H Y) X (Pi.single i0 1) =
      c * ((A : ℂ) * X i0 ^ (A - 1)) * X i1 ^ B * H X := by
  have hcoord : ∀ j : Fin p, DifferentiableAt ℂ (fun Y : ComplexSpace p => Y j) X :=
    fun j => (ContinuousLinearMap.proj j : ComplexSpace p →L[ℂ] ℂ).differentiableAt
  have hg : DifferentiableAt ℂ (fun Y : ComplexSpace p => c * Y i0 ^ A * Y i1 ^ B * H Y) X :=
    ((((hcoord i0).fun_pow A).const_mul c).mul ((hcoord i1).fun_pow B)).mul hHd
  have hpow : HasDerivAt (fun s : ℂ => (X i0 + s) ^ A) ((A : ℂ) * X i0 ^ (A - 1)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_add (X i0)).fun_pow A
    simpa using h
  have hφd : HasDerivAt (fun s : ℂ => c * (X i0 + s) ^ A * X i1 ^ B * H X)
      (c * ((A : ℂ) * X i0 ^ (A - 1)) * X i1 ^ B * H X) 0 :=
    ((hpow.const_mul c).mul_const (X i1 ^ B)).mul_const (H X)
  refine lcFderivAlong hg (fun s : ℂ => c * (X i0 + s) ^ A * X i1 ^ B * H X) ?_ hφd
  intro s
  have e0 : (X + s • (Pi.single i0 1 : ComplexSpace p)) i0 = X i0 + s := by simp
  have e1 : (X + s • (Pi.single i0 1 : ComplexSpace p)) i1 = X i1 := by simp [hne.symm]
  show c * (X + s • (Pi.single i0 1 : ComplexSpace p)) i0 ^ A * (X + s • (Pi.single i0 1 : ComplexSpace p)) i1 ^ B *
      H (X + s • (Pi.single i0 1 : ComplexSpace p)) = _
  rw [e0, e1, hinv0]

/-- The derivative in the second distinguished direction. -/
private lemma lcDerivI1 {X : ComplexSpace p} {i0 i1 : Fin p} (hne : i0 ≠ i1)
    {H : ComplexSpace p → ℂ} (hHd : DifferentiableAt ℂ H X)
    (hinv1 : ∀ (Z : ComplexSpace p) (s : ℂ), H (Z + s • Pi.single i1 1) = H Z) (c : ℂ) (A B : ℕ) :
    fderiv ℂ (fun Y : ComplexSpace p => c * Y i0 ^ A * Y i1 ^ B * H Y) X (Pi.single i1 1) =
      c * X i0 ^ A * ((B : ℂ) * X i1 ^ (B - 1)) * H X := by
  have hcoord : ∀ j : Fin p, DifferentiableAt ℂ (fun Y : ComplexSpace p => Y j) X :=
    fun j => (ContinuousLinearMap.proj j : ComplexSpace p →L[ℂ] ℂ).differentiableAt
  have hg : DifferentiableAt ℂ (fun Y : ComplexSpace p => c * Y i0 ^ A * Y i1 ^ B * H Y) X :=
    ((((hcoord i0).fun_pow A).const_mul c).mul ((hcoord i1).fun_pow B)).mul hHd
  have hpow : HasDerivAt (fun s : ℂ => (X i1 + s) ^ B) ((B : ℂ) * X i1 ^ (B - 1)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_add (X i1)).fun_pow B
    simpa using h
  have hφd : HasDerivAt (fun s : ℂ => c * X i0 ^ A * (X i1 + s) ^ B * H X)
      (c * X i0 ^ A * ((B : ℂ) * X i1 ^ (B - 1)) * H X) 0 :=
    ((hpow.const_mul (c * X i0 ^ A)).mul_const (H X))
  refine lcFderivAlong hg (fun s : ℂ => c * X i0 ^ A * (X i1 + s) ^ B * H X) ?_ hφd
  intro s
  have e0 : (X + s • (Pi.single i1 1 : ComplexSpace p)) i0 = X i0 := by simp [hne]
  have e1 : (X + s • (Pi.single i1 1 : ComplexSpace p)) i1 = X i1 + s := by simp
  show c * (X + s • (Pi.single i1 1 : ComplexSpace p)) i0 ^ A * (X + s • (Pi.single i1 1 : ComplexSpace p)) i1 ^ B *
      H (X + s • (Pi.single i1 1 : ComplexSpace p)) = _
  rw [e0, e1, hinv1]

/-- The jet of the monomial `Y i0 ^ a * Y i1 ^ b * H Y` along a word in the two directions. On an
open set where `H` is differentiable and invariant along both directions, the jet is the
falling-factorial coefficient times the remaining monomial. -/
private lemma lcCpjMonomial {U : Set (ComplexSpace p)} (hU : IsOpen U) {i0 i1 : Fin p}
    (hne : i0 ≠ i1) {H : ComplexSpace p → ℂ} (hH : ∀ X ∈ U, DifferentiableAt ℂ H X)
    (hinv0 : ∀ (Z : ComplexSpace p) (s : ℂ), H (Z + s • Pi.single i0 1) = H Z)
    (hinv1 : ∀ (Z : ComplexSpace p) (s : ℂ), H (Z + s • Pi.single i1 1) = H Z) (a b : ℕ) :
    ∀ L : List (Fin p), (∀ t ∈ L, t = i0 ∨ t = i1) → ∀ X ∈ U,
      complexProfileJet L (fun Y => Y i0 ^ a * Y i1 ^ b * H Y) X =
        ((a.descFactorial (L.count i0) : ℂ) * (b.descFactorial (L.count i1) : ℂ)) *
          X i0 ^ (a - L.count i0) * X i1 ^ (b - L.count i1) * H X := by
  intro L
  induction L with
  | nil =>
      intro _ X _
      simp [complexProfileJet]
  | cons i L ih =>
      intro hL X hX
      have hL' : ∀ t ∈ L, t = i0 ∨ t = i1 := fun t ht => hL t (List.mem_cons_of_mem _ ht)
      have hi : i = i0 ∨ i = i1 := hL i (List.mem_cons_self)
      have hEq : complexProfileJet L (fun Y => Y i0 ^ a * Y i1 ^ b * H Y) =ᶠ[nhds X]
          fun Y => ((a.descFactorial (L.count i0) : ℂ) * (b.descFactorial (L.count i1) : ℂ)) *
            Y i0 ^ (a - L.count i0) * Y i1 ^ (b - L.count i1) * H Y := by
        filter_upwards [hU.mem_nhds hX] with Y hY
        exact ih hL' Y hY
      show fderiv ℂ (complexProfileJet L (fun Y => Y i0 ^ a * Y i1 ^ b * H Y)) X
          (Pi.single i 1) = _
      rw [hEq.fderiv_eq]
      rcases hi with hi | hi
      · rw [hi, lcDerivI0 hne (hH X hX) hinv0]
        rw [List.count_cons_self, List.count_cons_of_ne hne, Nat.descFactorial_succ]
        rw [show a - (L.count i0 + 1) = a - L.count i0 - 1 by omega]
        push_cast
        ring
      · rw [hi, lcDerivI1 hne (hH X hX) hinv1]
        rw [List.count_cons_self, List.count_cons_of_ne hne.symm, Nat.descFactorial_succ]
        rw [show b - (L.count i1 + 1) = b - L.count i1 - 1 by omega]
        push_cast
        ring

end LeadChildTaylor

section LeadChildSlots

private theorem lcScaleStepIterate {m k : ℕ} (F : FlagSignature m k) (Bg : ComplexSpace m)
    (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F Bg X)^[d + 1] 0 i = (flagScaleStep F Bg X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      have := i.isLt
      omega
  | succ d ih =>
      intro i hi
      have hleft : ((flagScaleStep F Bg X)^[d + 1 + 1] 0) i
          = flagScaleStep F Bg X ((flagScaleStep F Bg X)^[d + 1] 0) i :=
        congrFun (Function.iterate_succ_apply' (flagScaleStep F Bg X) (d + 1) 0) i
      have hright : ((flagScaleStep F Bg X)^[d + 1] 0) i
          = flagScaleStep F Bg X ((flagScaleStep F Bg X)^[d] 0) i :=
        congrFun (Function.iterate_succ_apply' (flagScaleStep F Bg X) d 0) i
      rw [hleft, hright]
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · have hsum : (∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F Bg X)^[d + 1] 0) j)
            = ∑ j, (F.coefficient i j : ℂ) * ((flagScaleStep F Bg X)^[d] 0) j := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hji : j ≤ i
          · rw [F.triangular i j hji]
            simp
          · have hij : i < j := lt_of_not_ge hji
            have hval : i.val < j.val := Fin.lt_iff_val_lt_val.mp hij
            have hdj : m - d ≤ j.val := by omega
            rw [ih j hdj]
        simp only [flagScaleStep, dif_neg hfree, hsum]

private theorem lcScaleVectorFixed {m k : ℕ} (F : FlagSignature m k) (Bg : ComplexSpace m)
    (X : ComplexSpace k) :
    flagScaleStep F Bg X (flagScaleVector F Bg X) = flagScaleVector F Bg X := by
  funext j
  have hstable : (flagScaleStep F Bg X)^[m + 1] 0 j = (flagScaleStep F Bg X)^[m] 0 j :=
    lcScaleStepIterate F Bg X m j (by omega)
  rw [Function.iterate_succ_apply'] at hstable
  exact hstable

private theorem lcScaleVectorDependent {m k : ℕ} (F : FlagSignature m k) (Bg : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F Bg X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F Bg X j + Bg i) := by
  have h := congrFun (lcScaleVectorFixed F Bg X) i
  simp only [flagScaleStep, dif_neg hi] at h
  exact h.symm

/-- Dependent scales satisfy `Z_i = exp (∑_j c_{ij} Z_j + B_i)`. -/
theorem lcFlagScalesDependent (E : FlagChartExtension D) (x : ComplexSpace (n + k)) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScales E x i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScales E x j +
      E.background (complexOrdinaryPart x) i) := by
  simp only [flagScales]
  exact lcScaleVectorDependent F _ _ hi

/-- A first index bound from vanishing entries. -/
theorem lcFlagFirstIndexGe {m : ℕ} {ν : Space m} {j : ℕ} (hj : j ≤ m)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0) : j ≤ flagFirstIndex ν := by
  by_cases hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · rw [flagFirstIndex, dif_pos hex]
    by_contra h
    have hlt : Nat.find hex < j := by omega
    rcases Nat.find_spec hex with ⟨hl, hne⟩
    exact hne (hzero ⟨Nat.find hex, hl⟩ hlt)
  · rw [flagFirstIndex, dif_neg hex]
    exact hj

theorem lcFlagFirstIndexEq {m : ℕ} {ν : Space m} (i : Fin m)
    (hpos : ν i ≠ 0) (hzero : ∀ j : Fin m, j < i → ν j = 0) :
    flagFirstIndex ν = i.val := by
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hpos⟩
  have hle : Nat.find hex ≤ i.val := Nat.find_min' hex ⟨i.isLt, hpos⟩
  have hge : i.val ≤ Nat.find hex := by
    by_contra hlt
    have hlt' : Nat.find hex < i.val := not_le.mp hlt
    obtain ⟨hl, hne⟩ := Nat.find_spec hex
    have hj : (⟨Nat.find hex, hl⟩ : Fin m) < i := hlt'
    exact hne (hzero ⟨Nat.find hex, hl⟩ hj)
  have heq : Nat.find hex = i.val := le_antisymm hle hge
  unfold flagFirstIndex
  split_ifs
  exact heq

theorem lcOneVal (m : ℕ) : ((1 : Fin (m + 3)) : ℕ) = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

theorem lcTwoVal (m : ℕ) : ((2 : Fin (m + 3)) : ℕ) = 2 := by
  rw [Fin.val_two]

theorem lcTwoMod (m : ℕ) : (2 : ℕ) % (m + 3) = 2 := Nat.mod_eq_of_lt (by omega)

theorem lcExponentZero {A : PrimitiveFlagMap (.layer S C) D} :
    layerExponent A (0 : Fin (m + 3)) = (layerPrimary A).coefficient := by
  simp [layerExponent]

theorem lcExponentOne {A : PrimitiveFlagMap (.layer S C) D} :
    layerExponent A (1 : Fin (m + 3)) =
      (layerPrimary A).coefficient - F.coefficient (layerLeadNode A) := by
  simp [layerExponent, lcOneVal]

theorem lcExponentTwo {A : PrimitiveFlagMap (.layer S C) D} :
    layerExponent A (2 : Fin (m + 3)) = F.coefficient (layerLeadNode A) := by
  simp [layerExponent, lcTwoMod]

theorem lcFactorZero {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) :
    layerFactor Y (0 : Fin (m + 3)) w = Complex.exp (-Y.clock.value w) := by
  simp [layerFactor]

theorem lcFactorOne {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) :
    layerFactor Y (1 : Fin (m + 3)) w =
      Complex.exp (E.background w (layerLeadNode A) - Y.clock.value w) := by
  simp [layerFactor, lcOneVal]

theorem lcFactorTwo {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) :
    layerFactor Y (2 : Fin (m + 3)) w =
      Complex.exp (-E.background w (layerLeadNode A)) / (layerLeadCoeff A : ℂ) := by
  simp [layerFactor, lcTwoMod]

theorem lcRatioDependent {A : PrimitiveFlagMap (.layer S C) D} {l : Fin m}
    (hl : LayerRatioUsed A l) : l ∉ Set.range F.freeNode :=
  (layerPrimary A).primary_logs l hl.2

theorem lcLeadDependent {A : PrimitiveFlagMap (.layer S C) D} :
    layerLeadNode A ∉ Set.range F.freeNode :=
  (layerPrimary A).primary_logs (layerLeadNode A) (layerLeadCoeff_pos A).ne'

theorem lcLeadBefore {A : PrimitiveFlagMap (.layer S C) D} {p : Fin m}
    (hp : p < layerLeadNode A) : (layerPrimary A).coefficient p = 0 :=
  (layerPrimary A).positive_leading.choose_spec.2 p hp

theorem lcLayerArgTwo (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y κ d).argument (2 : Fin (m + 3)) x =
      1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) := by
  have hZ := lcFlagScalesDependent (F := F) E x (lcLeadDependent (A := A))
  unfold FlagPresentation.argument
  have hexp : (layerPresentation X C word Y κ d).exponent (2 : Fin (m + 3)) =
      F.coefficient (layerLeadNode A) := lcExponentTwo
  have hfac : (layerPresentation X C word Y κ d).factor (2 : Fin (m + 3)) (complexOrdinaryPart x) =
      Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A)) /
        (layerLeadCoeff A : ℂ) := lcFactorTwo Y _
  rw [hexp, hfac]
  simp only [flagShiftFrom, Nat.zero_le, if_true, ite_true]
  rw [hZ]
  have key : Complex.exp (-(∑ l, (F.coefficient (layerLeadNode A) l : ℂ) * flagScales E x l)) *
      Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A)) =
      (Complex.exp ((∑ j, (F.coefficient (layerLeadNode A) j : ℂ) * flagScales E x j) +
        E.background (complexOrdinaryPart x) (layerLeadNode A)))⁻¹ := by
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    ring
  calc Complex.exp (-(∑ l, (F.coefficient (layerLeadNode A) l : ℂ) * flagScales E x l)) *
        (Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A)) /
          (layerLeadCoeff A : ℂ))
      = (Complex.exp (-(∑ l, (F.coefficient (layerLeadNode A) l : ℂ) * flagScales E x l)) *
          Complex.exp (-E.background (complexOrdinaryPart x) (layerLeadNode A))) /
          (layerLeadCoeff A : ℂ) := by ring
    _ = (Complex.exp ((∑ j, (F.coefficient (layerLeadNode A) j : ℂ) * flagScales E x j) +
          E.background (complexOrdinaryPart x) (layerLeadNode A)))⁻¹ /
          (layerLeadCoeff A : ℂ) := by rw [key]
    _ = 1 / ((layerLeadCoeff A : ℂ) * Complex.exp ((∑ j, (F.coefficient (layerLeadNode A) j : ℂ) *
          flagScales E x j) + E.background (complexOrdinaryPart x) (layerLeadNode A))) := by
        field_simp

end LeadChildSlots

section LeadChildShifts

theorem lcUsedLt {A : PrimitiveFlagMap (.layer S C) D} {l : Fin m} (hl : LayerRatioUsed A l) :
    layerLeadNode A < l := by
  rcases lt_trichotomy (layerLeadNode A) l with h | h | h
  · exact h
  · exact absurd h.symm hl.1
  · exact absurd (lcLeadBefore h) hl.2

theorem lcPointAtFst (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (j : ℕ) (x : ComplexSpace (n + k)) (t : Fin (m + 3))
    (h : ¬ flagFirstIndex (layerExponent A t) < j) :
    ((layerPresentation X C word Y κ d).pointAt j x).1 t =
      (layerPresentation X C word Y κ d).argument t x := by
  have h' : ¬ (layerPresentation X C word Y κ d).Early j t := h
  unfold FlagPresentation.pointAt
  dsimp only
  rw [if_neg h']

theorem lcExponentRatio {A : PrimitiveFlagMap (.layer S C) D} {l : Fin m}
    (hl : LayerRatioUsed A l) :
    layerExponent A (layerRatioIndex l) =
      fun p => F.coefficient (layerLeadNode A) p - F.coefficient l p := by
  funext p
  unfold layerExponent
  have h3 : ¬ ((layerRatioIndex l).val = 0) := by simp [layerRatioIndex]
  have h1 : ¬ ((layerRatioIndex l).val = 1) := by simp [layerRatioIndex]
  have h2 : ¬ ((layerRatioIndex l).val = 2) := by simp [layerRatioIndex]
  have h3' : 3 ≤ (layerRatioIndex l).val := by simp [layerRatioIndex]
  simp only [h3, h1, h2, h3', dif_pos, if_false, dif_neg, not_false_eq_true]
  have hnode : layerRatioNode (layerRatioIndex l) h3' = l := by
    apply Fin.ext
    simp [layerRatioNode, layerRatioIndex]
  rw [hnode, if_pos hl]
  rfl

theorem lcFactorRatio {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (l : Fin m)
    (hl : LayerRatioUsed A l) (w : ComplexSpace n) :
    layerFactor Y (layerRatioIndex l) w =
      Complex.exp (E.background w l - E.background w (layerLeadNode A)) := by
  unfold layerFactor
  have h3 : ¬ ((layerRatioIndex l).val = 0) := by simp [layerRatioIndex]
  have h1 : ¬ ((layerRatioIndex l).val = 1) := by simp [layerRatioIndex]
  have h2 : ¬ ((layerRatioIndex l).val = 2) := by simp [layerRatioIndex]
  have h3' : 3 ≤ (layerRatioIndex l).val := by simp [layerRatioIndex]
  simp only [h3, h1, h2, h3', dif_pos, if_false, dif_neg, not_false_eq_true]
  have hnode : layerRatioNode (layerRatioIndex l) h3' = l := by
    apply Fin.ext
    simp [layerRatioNode, layerRatioIndex]
  rw [hnode, if_pos hl]

theorem lcRatioArgument (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (x : ComplexSpace (n + k)) (l : Fin m) (hl : LayerRatioUsed A l) :
    ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
        (layerRatioIndex l) =
      flagScales E x l / flagScales E x (layerLeadNode A) := by
  have hi_lt : (layerLeadNode A) < l := lcUsedLt hl
  have hnot : ¬ flagFirstIndex (layerExponent A (layerRatioIndex l)) <
      (layerLeadNode A).val + 1 := by
    rw [lcExponentRatio hl]
    intro hlt
    have hge := lcFlagFirstIndexGe (ν := fun p => F.coefficient (layerLeadNode A) p -
        F.coefficient l p) (j := (layerLeadNode A).val + 1) (by omega) (by
        intro p hp
        have hpi : p ≤ layerLeadNode A := by
          apply Fin.le_def.mpr
          omega
        have hpl : p < l := lt_of_le_of_lt hpi hi_lt
        simp only [F.triangular _ _ hpi, F.triangular _ _ hpl.le, sub_zero])
    omega
  rw [lcPointAtFst X C word Y κ d _ x (layerRatioIndex l) hnot]
  unfold FlagPresentation.argument
  rw [show (layerPresentation X C word Y κ d).exponent (layerRatioIndex l) =
      layerExponent A (layerRatioIndex l) from rfl, lcExponentRatio hl,
    show (layerPresentation X C word Y κ d).factor (layerRatioIndex l) (complexOrdinaryPart x) =
      layerFactor Y (layerRatioIndex l) (complexOrdinaryPart x) from rfl,
    lcFactorRatio Y l hl]
  have hZl := lcFlagScalesDependent (F := F) E x (lcRatioDependent hl)
  have hZi := lcFlagScalesDependent (F := F) E x (lcLeadDependent (A := A))
  simp only [flagShiftFrom, Nat.zero_le, if_true, ite_true]
  rw [hZl, hZi, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]
  ring

theorem lcClockCoefficientsEq {A : PrimitiveFlagMap (.layer S C) D} :
    clockCoefficients (A.clockExpression 0) = (layerPrimary A).coefficient := by
  have key : ∀ r, A.clockExpression 0 = ClockExpression.primary r →
      clockCoefficients (A.clockExpression 0) = (A.primary r).coefficient := by
    intro r hr
    rw [hr]
    rfl
  exact key _ (layer_clock_primary A).choose_spec

theorem lcThetaLead (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (κ d : ℕ) (x : ComplexSpace (n + k)) :
    (layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A) *
        (1 + layerTheta Y ((layerPresentation X C word Y κ d).pointAt
          ((layerLeadNode A).val + 1) x)) =
      flagComplexClock E (A.clockExpression 0) Y.clock x := by
  classical
  have hZi : flagScales E x (layerLeadNode A) ≠ 0 := by
    rw [lcFlagScalesDependent E x (lcLeadDependent (A := A))]
    exact Complex.exp_ne_zero _
  have hA : (layerLeadCoeff A : ℂ) ≠ 0 := by
    exact_mod_cast (layerLeadCoeff_pos A).ne'
  have hpt2 : ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
      (2 : Fin (m + 3)) =
      1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) := by
    rw [lcPointAtFst X C word Y κ d _ x (2 : Fin (m + 3))]
    · exact lcLayerArgTwo X C word Y κ d x
    · rw [lcExponentTwo]
      intro hlt
      have hge := lcFlagFirstIndexGe (ν := F.coefficient (layerLeadNode A))
        (j := (layerLeadNode A).val + 1) (by omega) (by
          intro p hp
          have hpi : p ≤ layerLeadNode A := Fin.le_def.mpr (by omega)
          exact F.triangular _ _ hpi)
      omega
  have hratio : ∀ l : Fin m,
      (layerRatioCoeff A l : ℂ) *
          ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
            (layerRatioIndex l) =
        if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) / (layerLeadCoeff A : ℂ) *
            (flagScales E x l / flagScales E x (layerLeadNode A)) := by
    intro l
    by_cases hli : l = layerLeadNode A
    · simp [layerRatioCoeff, hli]
    · by_cases hc : (layerPrimary A).coefficient l = 0
      · simp [layerRatioCoeff, hli, hc]
      · have hused : LayerRatioUsed A l := ⟨hli, hc⟩
        rw [lcRatioArgument X C word Y κ d x l hused, if_neg hli]
        simp only [layerRatioCoeff, if_neg hli, Complex.ofReal_div]
  have hsum_ratio : (∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
            (layerRatioIndex l)) =
        ∑ l : Fin m, (if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) / (layerLeadCoeff A : ℂ) *
            (flagScales E x l / flagScales E x (layerLeadNode A))) :=
    Finset.sum_congr rfl (fun l _ => hratio l)
  have hq : flagComplexClock E (A.clockExpression 0) Y.clock x =
      ∑ l, ((layerPrimary A).coefficient l : ℂ) * flagScales E x l +
        Y.clock.value (complexOrdinaryPart x) := by
    unfold flagComplexClock
    rw [lcClockCoefficientsEq]
  have hunfold : layerTheta Y ((layerPresentation X C word Y κ d).pointAt
          ((layerLeadNode A).val + 1) x) =
      (∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
          ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
            (layerRatioIndex l)) +
        Y.clock.value (complexOrdinaryPart x) *
          (1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A))) := by
    unfold layerTheta
    rw [hpt2]
    rfl
  rw [hunfold, hsum_ratio, hq]
  have hS : ∑ l : Fin m, ((layerPrimary A).coefficient l : ℂ) * flagScales E x l =
      (layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A) +
        ∑ l : Fin m, (if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) * flagScales E x l) := by
    have h1 : ∀ l : Fin m, ((layerPrimary A).coefficient l : ℂ) * flagScales E x l =
        (if l = layerLeadNode A then (layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)
          else 0) +
        (if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) * flagScales E x l) := by
      intro l
      by_cases h : l = layerLeadNode A
      · simp [h, layerLeadCoeff]
      · simp [h]
    rw [Finset.sum_congr rfl (fun l _ => h1 l), Finset.sum_add_distrib]
    simp
  have hT : (layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A) *
      (∑ l : Fin m, (if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) / (layerLeadCoeff A : ℂ) *
            (flagScales E x l / flagScales E x (layerLeadNode A)))) =
      ∑ l : Fin m, (if l = layerLeadNode A then 0 else
          ((layerPrimary A).coefficient l : ℂ) * flagScales E x l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : l = layerLeadNode A
    · simp [h]
    · simp only [if_neg h]
      field_simp
  have hX : (layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A) *
      (Y.clock.value (complexOrdinaryPart x) *
        (1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)))) =
      Y.clock.value (complexOrdinaryPart x) := by
    field_simp
  linear_combination hT - hS + hX

theorem lcShiftSplit (x : ComplexSpace (n + k))
    (e : Space m) (lead : Fin m) (c : ℝ)
    (hbefore : ∀ l : Fin m, l < lead → e l = 0) (hlead : e lead = c) :
    flagShiftFrom E (lead.val + 1) e x =
      Complex.exp ((c : ℂ) * flagScales E x lead) * flagShiftFrom E 0 e x := by
  unfold flagShiftFrom
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ l : Fin m, (if 0 ≤ l.val then (e l : ℂ) * flagScales E x l else 0) =
      (if lead.val + 1 ≤ l.val then (e l : ℂ) * flagScales E x l else 0) +
      (if l = lead then (e l : ℂ) * flagScales E x l else 0) := by
    intro l
    rcases lt_trichotomy l lead with hl | hl | hl
    · have he : e l = 0 := hbefore l hl
      have hv : l.val < lead.val := hl
      have hne : l ≠ lead := ne_of_lt hl
      have hnle : ¬ (lead.val + 1 ≤ l.val) := by omega
      simp [he, hnle, hne]
    · subst hl
      simp
    · have hv : lead.val < l.val := hl
      have hne : l ≠ lead := ne_of_gt hl
      have hle : lead.val + 1 ≤ l.val := hv
      simp [hle, hne]
  have hsplit : (∑ l : Fin m, if 0 ≤ l.val then (e l : ℂ) * flagScales E x l else 0) =
      (∑ l : Fin m, if lead.val + 1 ≤ l.val then (e l : ℂ) * flagScales E x l else 0) +
        (c : ℂ) * flagScales E x lead := by
    rw [Finset.sum_congr rfl (fun l _ => key l), Finset.sum_add_distrib]
    congr 1
    simp [hlead]
  rw [hsplit]
  ring

theorem lcArgZero (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y κ d).argument (0 : Fin (m + 3)) x =
      Complex.exp (-flagComplexClock E (A.clockExpression 0) Y.clock x) := by
  unfold FlagPresentation.argument
  change flagShiftFrom E 0 (layerExponent A 0) x * layerFactor Y 0 (complexOrdinaryPart x) = _
  rw [lcExponentZero, lcFactorZero]
  unfold flagShiftFrom flagComplexClock
  rw [lcClockCoefficientsEq, ← Complex.exp_add]
  congr 1
  simp only [Nat.zero_le, if_true, ite_true]
  ring

theorem lcArgOne (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y κ d).argument (1 : Fin (m + 3)) x =
      flagScales E x (layerLeadNode A) *
        Complex.exp (-flagComplexClock E (A.clockExpression 0) Y.clock x) := by
  unfold FlagPresentation.argument
  change flagShiftFrom E 0 (layerExponent A 1) x * layerFactor Y 1 (complexOrdinaryPart x) = _
  rw [lcExponentOne, lcFactorOne]
  have hZ := lcFlagScalesDependent (F := F) E x (lcLeadDependent (A := A))
  unfold flagShiftFrom flagComplexClock
  rw [lcClockCoefficientsEq, hZ, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Nat.zero_le, if_true, ite_true, Pi.sub_apply, Complex.ofReal_sub, sub_mul,
    Finset.sum_sub_distrib]
  ring

theorem lcShifted (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) (t : Fin (m + 3))
    (hbefore : ∀ l : Fin m, l < layerLeadNode A → layerExponent A t l = 0)
    (hlead : layerExponent A t (layerLeadNode A) = layerLeadCoeff A) :
    (layerPresentation X C word Y κ d).shifted ((layerLeadNode A).val + 1) t x =
      Complex.exp ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) *
        (layerPresentation X C word Y κ d).argument t x := by
  change flagShiftFrom E ((layerLeadNode A).val + 1) (layerExponent A t) x *
      layerFactor Y t (complexOrdinaryPart x) =
    Complex.exp ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) *
      (flagShiftFrom E 0 (layerExponent A t) x * layerFactor Y t (complexOrdinaryPart x))
  rw [lcShiftSplit x (layerExponent A t) (layerLeadNode A) (layerLeadCoeff A) hbefore hlead]
  ring

theorem lcShiftedZero (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y κ d).shifted ((layerLeadNode A).val + 1) (0 : Fin (m + 3)) x =
      Complex.exp ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) *
        Complex.exp (-flagComplexClock E (A.clockExpression 0) Y.clock x) := by
  rw [lcShifted X C word Y κ d x (0 : Fin (m + 3)), lcArgZero X C word Y κ d x]
  · intro l hl
    rw [lcExponentZero]
    exact lcLeadBefore hl
  · rw [lcExponentZero]
    rfl

theorem lcShiftedOne (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    (layerPresentation X C word Y κ d).shifted ((layerLeadNode A).val + 1) (1 : Fin (m + 3)) x =
      Complex.exp ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) *
        (flagScales E x (layerLeadNode A) *
          Complex.exp (-flagComplexClock E (A.clockExpression 0) Y.clock x)) := by
  rw [lcShifted X C word Y κ d x (1 : Fin (m + 3)), lcArgOne X C word Y κ d x]
  · intro l hl
    rw [lcExponentOne, Pi.sub_apply, lcLeadBefore hl, F.triangular _ _ hl.le]
    simp
  · rw [lcExponentOne, Pi.sub_apply, F.triangular _ _ le_rfl, sub_zero]
    rfl

theorem lcEarlyZero (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ) :
    (layerPresentation X C word Y κ d).Early ((layerLeadNode A).val + 1) (0 : Fin (m + 3)) := by
  unfold FlagPresentation.Early
  change flagFirstIndex (layerExponent A 0) < _
  rw [lcExponentZero, lcFlagFirstIndexEq (layerLeadNode A) (layerLeadCoeff_pos A).ne'
    (fun j hj => lcLeadBefore hj)]
  omega

theorem lcEarlyOne (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ) :
    (layerPresentation X C word Y κ d).Early ((layerLeadNode A).val + 1) (1 : Fin (m + 3)) := by
  unfold FlagPresentation.Early
  change flagFirstIndex (layerExponent A 1) < _
  rw [lcExponentOne, lcFlagFirstIndexEq (layerLeadNode A) (by
      rw [Pi.sub_apply, F.triangular _ _ le_rfl, sub_zero]
      exact (layerLeadCoeff_pos A).ne') (fun j hj => by
      rw [Pi.sub_apply, lcLeadBefore hj, F.triangular _ _ hj.le]
      simp)]
  omega

theorem lcEarlyCases (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (hj : (layerLeadNode A).val + 1 ≤ m) {t : Fin (m + 3)}
    (hE : (layerPresentation X C word Y κ d).Early ((layerLeadNode A).val + 1) t)
    (h0 : t ≠ 0) (h1 : t ≠ 1) :
    ∃ l : Fin m, t = layerRatioIndex l ∧ ¬ LayerRatioUsed A l := by
  unfold FlagPresentation.Early at hE
  change flagFirstIndex (layerExponent A t) < _ at hE
  have hv0 : t.val ≠ 0 := fun h => h0 (Fin.ext (by rw [h]; rfl))
  have hv1 : t.val ≠ 1 := fun h => h1 (Fin.ext (by rw [h, lcOneVal]))
  by_cases h2 : t.val = 2
  · exfalso
    have ht : t = 2 := Fin.ext (by rw [h2, lcTwoVal])
    rw [ht, lcExponentTwo] at hE
    have hge := lcFlagFirstIndexGe (ν := F.coefficient (layerLeadNode A))
      (j := (layerLeadNode A).val + 1) hj
      (fun p hp => F.triangular _ _ (Fin.le_def.mpr (by omega)))
    omega
  · obtain ⟨l, hl⟩ : ∃ l : Fin m, l.val + 3 = t.val :=
      ⟨⟨t.val - 3, by omega⟩, by simp only; omega⟩
    have ht : t = layerRatioIndex l := Fin.ext (by simp only [layerRatioIndex]; omega)
    refine ⟨l, ht, ?_⟩
    intro hused
    subst ht
    rw [lcExponentRatio hused] at hE
    have hge := lcFlagFirstIndexGe
      (ν := fun p => F.coefficient (layerLeadNode A) p - F.coefficient l p)
      (j := (layerLeadNode A).val + 1) hj (fun p hp => by
        have hpi : p ≤ layerLeadNode A := Fin.le_def.mpr (by omega)
        have hpl : p ≤ l := le_trans hpi (lcUsedLt hused).le
        simp only [F.triangular _ _ hpi, F.triangular _ _ hpl, sub_zero])
    omega

theorem lcRatioIndexInj {l l' : Fin m} (h : layerRatioIndex l = layerRatioIndex l') : l = l' := by
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [layerRatioIndex] at this
  omega

theorem lcThetaInv {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) (t : Fin (m + 3)) (ht2 : t ≠ 2)
    (hc : ∀ l : Fin m, layerRatioIndex l = t → layerRatioCoeff A l = 0)
    (X : ComplexSpace (m + 3)) (s : ℂ) :
    layerTheta Y (X + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3)), w) =
      layerTheta Y (X, w) := by
  have h2 : (X + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) 2 = X 2 := by
    have : (2 : Fin (m + 3)) ≠ t := fun h => ht2 h.symm
    simp [Pi.single_apply, this]
  have hsum : ∑ l : Fin m, (layerRatioCoeff A l : ℂ) *
      (X + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) (layerRatioIndex l) =
      ∑ l : Fin m, (layerRatioCoeff A l : ℂ) * X (layerRatioIndex l) := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : layerRatioIndex l = t
    · rw [hc l hl]
      simp
    · simp [Pi.single_apply, hl]
  unfold layerTheta
  dsimp only
  rw [hsum, h2]

theorem lcValueInv (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) {A : PrimitiveFlagMap (.layer S C) D} (word : List (Fin a)) (Y : LayerChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (t : Fin (m + 3)) (h0 : t ≠ 0) (h1 : t ≠ 1) (ht2 : t ≠ 2)
    (hc : ∀ l : Fin m, layerRatioIndex l = t → layerRatioCoeff A l = 0)
    (Z : ComplexSpace (m + 3)) (s : ℂ) :
    layerValue X C word Y κ d (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3)), w) =
      layerValue X C word Y κ d (Z, w) := by
  have c0 : (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) 0 = Z 0 := by
    have : (0 : Fin (m + 3)) ≠ t := fun h => h0 h.symm
    simp [Pi.single_apply, this]
  have c1 : (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) 1 = Z 1 := by
    have : (1 : Fin (m + 3)) ≠ t := fun h => h1 h.symm
    simp [Pi.single_apply, this]
  have c2 : (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) 2 = Z 2 := by
    have : (2 : Fin (m + 3)) ≠ t := fun h => ht2 h.symm
    simp [Pi.single_apply, this]
  unfold layerValue
  dsimp only
  simp only [c0, c1, c2, lcThetaInv Y w t ht2 hc Z s]

end LeadChildShifts

section LeadChildTaylorLayer

/-- The multi-index of the charge-`ℓ` child: `κ - ℓ` on the clock slot `0`, `ℓ` on the slot `1`. -/
def lcBeta (m κ ℓ : ℕ) : Fin (m + 3) → ℕ :=
  fun t => if t = 0 then κ - ℓ else if t = 1 then ℓ else 0

theorem lcZeroNeOne (m : ℕ) : (0 : Fin (m + 3)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp [lcOneVal] at this

theorem lcZeroNeTwo (m : ℕ) : (0 : Fin (m + 3)) ≠ 2 := by
  intro h
  have := congrArg Fin.val h
  simp [lcTwoMod] at this

theorem lcOneNeTwo (m : ℕ) : (1 : Fin (m + 3)) ≠ 2 := by
  intro h
  have := congrArg Fin.val h
  simp [lcOneVal, lcTwoMod] at this

theorem lcBeta_zero (m κ ℓ : ℕ) : lcBeta m κ ℓ 0 = κ - ℓ := by
  simp [lcBeta]

theorem lcBeta_one (m κ ℓ : ℕ) : lcBeta m κ ℓ 1 = ℓ := by
  have h : (1 : Fin (m + 3)) ≠ 0 := fun h => lcZeroNeOne m h.symm
  simp [lcBeta, h]

theorem lcBeta_other {m κ ℓ : ℕ} {t : Fin (m + 3)} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    lcBeta m κ ℓ t = 0 := by
  simp [lcBeta, h0, h1]

theorem lcMultiIndexCount0 {m κ ℓ : ℕ} :
    (multiIndexList (lcBeta m κ ℓ)).count 0 = κ - ℓ := by
  rw [lcMultiIndexListCount, lcBeta_zero]

theorem lcMultiIndexCount1 {m κ ℓ : ℕ} :
    (multiIndexList (lcBeta m κ ℓ)).count 1 = ℓ := by
  rw [lcMultiIndexListCount, lcBeta_one]

theorem lcMemLetters {m κ ℓ : ℕ} {t : Fin (m + 3)} (ht : t ∈ multiIndexList (lcBeta m κ ℓ)) :
    t = 0 ∨ t = 1 := by
  by_contra h
  push_neg at h
  have h0 : lcBeta m κ ℓ t = 0 := lcBeta_other h.1 h.2
  have hc : (multiIndexList (lcBeta m κ ℓ)).count t = 0 := by
    rw [lcMultiIndexListCount, h0]
  exact (List.count_pos_iff.mpr ht).ne' hc

theorem lcRatioIndexNe {m : ℕ} (l : Fin m) (k : Fin (m + 3)) (hk : k.val < 3) :
    layerRatioIndex l ≠ k := by
  intro h
  have := congrArg Fin.val h
  simp only [layerRatioIndex] at this
  omega

/-- The inverse-clock factor of charge `ℓ` and inverse degree `d`, scaled by the coefficient `J`, as a
function of the complex coordinates. -/
def lcHFun {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (w : ComplexSpace n)
    (J : ℂ) (ℓ d : ℕ) (Z : ComplexSpace (m + 3)) : ℂ :=
  J * (((layerLeadCoeff A : ℂ) * (1 + layerTheta Y (Z, w))) ^ ℓ *
    (Z 2 * (1 + layerTheta Y (Z, w))⁻¹) ^ d)

/-- The `t`-th coordinate function is analytic. -/
theorem lcCoordAnalytic {p : ℕ} (j : Fin p) (Z : ComplexSpace p) :
    AnalyticAt ℂ (fun Z : ComplexSpace p => Z j) Z :=
  (ContinuousLinearMap.proj j : ComplexSpace p →L[ℂ] ℂ).analyticAt Z

theorem lcThetaAnalytic {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) (Z : ComplexSpace (m + 3)) :
    AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => layerTheta Y (Z, w)) Z := by
  unfold layerTheta
  dsimp only
  exact (Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul (lcCoordAnalytic (layerRatioIndex l) Z)).add
    (analyticAt_const.mul (lcCoordAnalytic 2 Z))

theorem lcOneAddNe {A : PrimitiveFlagMap (.layer S C) D} {Y : LayerChartData A E}
    {y : (Fin (m + 3) → ℂ) × ComplexSpace n} (hy : y ∈ layerRoom (B := B) Y) :
    1 + layerTheta Y y ≠ 0 := by
  intro hz
  have htheta_eq : layerTheta Y y = -1 := by linear_combination hz
  have hb := hy.2.2
  rw [htheta_eq, norm_neg, norm_one] at hb
  norm_num at hb

theorem lcHFunAnalytic {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) (J : ℂ) (ℓ d : ℕ) (Z : ComplexSpace (m + 3))
    (hZ : 1 + layerTheta Y (Z, w) ≠ 0) :
    AnalyticAt ℂ (lcHFun Y w J ℓ d) Z := by
  have hu : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => 1 + layerTheta Y (Z, w)) Z :=
    analyticAt_const.add (lcThetaAnalytic Y w Z)
  have hinv : AnalyticAt ℂ (fun Z : ComplexSpace (m + 3) => (1 + layerTheta Y (Z, w))⁻¹) Z :=
    hu.inv hZ
  unfold lcHFun
  exact analyticAt_const.mul (((analyticAt_const.mul hu).pow ℓ).mul
    (((lcCoordAnalytic 2 Z).mul hinv).pow d))

theorem lcHFunInv {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E)
    (w : ComplexSpace n) (J : ℂ) (ℓ d : ℕ) (t : Fin (m + 3)) (ht2 : t ≠ 2)
    (hc : ∀ l : Fin m, layerRatioIndex l = t → layerRatioCoeff A l = 0)
    (Z : ComplexSpace (m + 3)) (s : ℂ) :
    lcHFun Y w J ℓ d (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) = lcHFun Y w J ℓ d Z := by
  have h2 : (Z + s • (Pi.single t (1 : ℂ) : ComplexSpace (m + 3))) 2 = Z 2 := by
    have : (2 : Fin (m + 3)) ≠ t := fun h => ht2 h.symm
    simp [Pi.single_apply, this]
  unfold lcHFun
  rw [lcThetaInv Y w t ht2 hc Z s, h2]

theorem lcValueSum (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (w : ComplexSpace n) (Z : ComplexSpace (m + 3)) :
    layerValue X C word Y κ d (Z, w) =
      ∑ ℓ ∈ Finset.range (κ + 1), Z 0 ^ (κ - ℓ) * Z 1 ^ ℓ *
        lcHFun Y w (layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y w)) ℓ d Z := by
  unfold layerValue
  dsimp only
  refine Finset.sum_congr rfl (fun ℓ _ => ?_)
  unfold lcHFun
  simp only [mul_pow]
  ring

/-- The `ℓ`-th term of the decomposition of the layer value along the first two coordinates. -/
def lcTerm (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d ℓ : ℕ)
    (w : ComplexSpace n) : ComplexSpace (m + 3) → ℂ :=
  fun Z => Z 0 ^ (κ - ℓ) * Z 1 ^ ℓ *
    lcHFun Y w (layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y w)) ℓ d Z

end LeadChildTaylorLayer

section LeadChildTaylorValue

theorem lcCpjValue (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy : y ∈ layerRoom (B := B) Y) (ℓ : ℕ)
    (hℓ : ℓ ∈ Finset.range (κ + 1)) :
    complexProfileJet (multiIndexList (lcBeta m κ ℓ))
        (fun Z : ComplexSpace (m + 3) => layerValue X C word Y κ d (Z, y.2)) y.1 =
      ((κ - ℓ).factorial : ℂ) * (ℓ.factorial : ℂ) *
        lcHFun Y y.2 (layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2))
          ℓ d y.1 := by
  classical
  have hU : IsOpen ((fun Z : ComplexSpace (m + 3) => (Z, y.2)) ⁻¹' layerRoom (B := B) Y) :=
    (isOpen_layerRoom (B := B) Y).preimage (Continuous.prodMk continuous_id continuous_const)
  have hyU : y.1 ∈ ((fun Z : ComplexSpace (m + 3) => (Z, y.2)) ⁻¹' layerRoom (B := B) Y) := by
    show (y.1, y.2) ∈ layerRoom (B := B) Y
    rw [Prod.mk.eta]
    exact hy
  have hfun : (fun Z : ComplexSpace (m + 3) => layerValue X C word Y κ d (Z, y.2)) =
      fun Z => ∑ ℓ' ∈ Finset.range (κ + 1), lcTerm X C word Y κ d ℓ' y.2 Z := by
    funext Z
    rw [lcValueSum X C word Y κ d y.2 Z]
    rfl
  have hanal : ∀ ℓ' ∈ Finset.range (κ + 1), AnalyticOnNhd ℂ (lcTerm X C word Y κ d ℓ' y.2)
      ((fun Z : ComplexSpace (m + 3) => (Z, y.2)) ⁻¹' layerRoom (B := B) Y) := by
    intro ℓ' _ Z hZ
    have hne : 1 + layerTheta Y (Z, y.2) ≠ 0 := lcOneAddNe (y := (Z, y.2)) hZ
    unfold lcTerm
    exact (((lcCoordAnalytic 0 Z).pow _).mul ((lcCoordAnalytic 1 Z).pow _)).mul
      (lcHFunAnalytic Y y.2 _ ℓ' d Z hne)
  have hmono : ∀ ℓ' : ℕ, complexProfileJet (multiIndexList (lcBeta m κ ℓ))
      (lcTerm X C word Y κ d ℓ' y.2) y.1 =
      (((κ - ℓ').descFactorial (κ - ℓ) : ℂ) * ((ℓ').descFactorial ℓ : ℂ)) *
        y.1 0 ^ (κ - ℓ' - (κ - ℓ)) * y.1 1 ^ (ℓ' - ℓ) *
        lcHFun Y y.2 (layerJetCoefficient C word X.coefficient κ ℓ' d (layerBoundedPointAt Y y.2))
          ℓ' d y.1 := by
    intro ℓ'
    have hm := lcCpjMonomial hU (lcZeroNeOne m)
      (H := lcHFun Y y.2 (layerJetCoefficient C word X.coefficient κ ℓ' d (layerBoundedPointAt Y y.2))
        ℓ' d)
      (fun Z hZ => (lcHFunAnalytic Y y.2 _ ℓ' d Z (lcOneAddNe (y := (Z, y.2)) hZ)).differentiableAt)
      (fun Z s => lcHFunInv Y y.2 _ ℓ' d 0 (lcZeroNeTwo m)
        (fun l hl => absurd hl (lcRatioIndexNe l 0 (by simp))) Z s)
      (fun Z s => lcHFunInv Y y.2 _ ℓ' d 1 (lcOneNeTwo m)
        (fun l hl => absurd hl (lcRatioIndexNe l 1 (by rw [lcOneVal]; omega))) Z s)
      (κ - ℓ') ℓ' (multiIndexList (lcBeta m κ ℓ)) (fun t ht => lcMemLetters ht) y.1 hyU
    rw [lcMultiIndexCount0, lcMultiIndexCount1] at hm
    exact hm
  rw [hfun]
  rw [show complexProfileJet (multiIndexList (lcBeta m κ ℓ))
      (fun Z => ∑ ℓ' ∈ Finset.range (κ + 1), lcTerm X C word Y κ d ℓ' y.2 Z) y.1 =
      ∑ ℓ' ∈ Finset.range (κ + 1), complexProfileJet (multiIndexList (lcBeta m κ ℓ))
        (lcTerm X C word Y κ d ℓ' y.2) y.1 from
    lcCpjSum hU (Finset.range (κ + 1)) (fun ℓ' => lcTerm X C word Y κ d ℓ' y.2)
      (multiIndexList (lcBeta m κ ℓ)) hanal y.1 hyU]
  rw [Finset.sum_eq_single ℓ]
  · rw [hmono ℓ]
    simp only [Nat.sub_self, pow_zero, Nat.descFactorial_self, mul_one, one_mul, Nat.cast_mul]
  · intro ℓ' hℓ' hne
    rw [hmono ℓ']
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
      simp
    · have hk : (κ - ℓ').descFactorial (κ - ℓ) = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr (by have := Finset.mem_range.mp hℓ'; omega)
      rw [hk]
      simp
  · intro h
    exact absurd hℓ h

theorem lcTaylorTermGen (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy : y ∈ layerRoom (B := B) Y) (ℓ : ℕ)
    (hℓ : ℓ ∈ Finset.range (κ + 1)) :
    smallTaylorCoeff (layerValue X C word Y κ d) y (lcBeta m κ ℓ) =
      layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y y.2) *
        (((layerLeadCoeff A : ℂ) * (1 + layerTheta Y y)) ^ ℓ *
          (y.1 2 * (1 + layerTheta Y y)⁻¹) ^ d) := by
  rw [lcSmallTaylorSlice (isOpen_layerRoom (B := B) Y) (analyticOnNhd_layerValue X C word Y κ d) hy]
  have hprod : ∏ t : Fin (m + 3), ((lcBeta m κ ℓ t).factorial : ℂ) =
      ((κ - ℓ).factorial : ℂ) * (ℓ.factorial : ℂ) := by
    rw [Fintype.prod_eq_mul (0 : Fin (m + 3)) 1 (lcZeroNeOne m)
      (fun t ht => by rw [lcBeta_other ht.1 ht.2]; simp)]
    rw [lcBeta_zero, lcBeta_one]
  rw [hprod, lcCpjValue X C word Y κ d y hy ℓ hℓ]
  have hfac : ((κ - ℓ).factorial : ℂ) * (ℓ.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [mul_div_cancel_left₀ _ hfac]
  simp only [lcHFun, Prod.mk.eta]

theorem lcTaylorZero (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (hj : (layerLeadNode A).val + 1 ≤ m)
    (y : (Fin (m + 3) → ℂ) × ComplexSpace n) (hy : y ∈ layerRoom (B := B) Y) (β : Fin (m + 3) → ℕ)
    {t : Fin (m + 3)} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hβt : β t ≠ 0)
    (hEt : (layerPresentation X C word Y κ d).Early ((layerLeadNode A).val + 1) t) :
    smallTaylorCoeff (layerValue X C word Y κ d) y β = 0 := by
  obtain ⟨l, rfl, hunused⟩ := lcEarlyCases X C word Y κ d hj hEt ht0 ht1
  rw [lcSmallTaylorSlice (isOpen_layerRoom (B := B) Y) (analyticOnNhd_layerValue X C word Y κ d) hy]
  have hc : ∀ l' : Fin m, layerRatioIndex l' = layerRatioIndex l → layerRatioCoeff A l' = 0 := by
    intro l' hl'
    have hll : l' = l := lcRatioIndexInj hl'
    subst hll
    by_cases hli : l' = layerLeadNode A
    · simp [layerRatioCoeff, hli]
    · have hc0 : (layerPrimary A).coefficient l' = 0 := by
        by_contra hne
        exact hunused ⟨hli, hne⟩
      simp [layerRatioCoeff, hli, hc0]
  have hzero := lcCpjZero (g := fun Z : ComplexSpace (m + 3) => layerValue X C word Y κ d (Z, y.2))
    (u := layerRatioIndex l)
    (fun Z s => lcValueInv X C word Y κ d y.2 (layerRatioIndex l)
      (lcRatioIndexNe l 0 (by simp)) (lcRatioIndexNe l 1 (by rw [lcOneVal]; omega))
      (lcRatioIndexNe l 2 (by rw [lcTwoVal]; omega)) hc Z s)
    (multiIndexList β)
    (List.count_pos_iff.mp (by rw [lcMultiIndexListCount]; omega)) y.1
  rw [hzero, zero_div]

end LeadChildTaylorValue

section LeadChildExtract

theorem lcMatchesBeta (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (hlt : (layerLeadNode A).val + 1 ≤ m) (ℓ : ℕ) (hℓ : ℓ ≤ κ) :
    (layerPresentation X C word Y κ d).Matches ((layerLeadNode A).val + 1) hlt
      (layerLeadPrefix A κ) (lcBeta m κ ℓ) := by
  refine ⟨fun (t : Fin (m + 3)) ht => ?_, fun l => ?_⟩
  · by_cases h0 : t = 0
    · subst h0
      exact absurd (lcEarlyZero X C word Y κ d) ht
    by_cases h1 : t = 1
    · subst h1
      exact absurd (lcEarlyOne X C word Y κ d) ht
    exact lcBeta_other h0 h1
  · show ∑ t : Fin (m + 3), (lcBeta m κ ℓ t : ℝ) *
        layerExponent A t ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ = layerLeadPrefix A κ l
    rw [Fintype.sum_eq_add (0 : Fin (m + 3)) 1 (lcZeroNeOne m)
      (fun t ht => by rw [lcBeta_other ht.1 ht.2]; simp)]
    rw [lcBeta_zero, lcBeta_one, lcExponentZero, lcExponentOne]
    have hF : F.coefficient (layerLeadNode A) ⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ = 0 :=
      F.triangular _ _ (Fin.le_def.mpr (by have := l.isLt; simp only; omega))
    have hcast : ((κ - ℓ : ℕ) : ℝ) = (κ : ℝ) - ℓ := Nat.cast_sub hℓ
    by_cases hp : l.val = (layerLeadNode A).val
    · have hpl : (⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ : Fin m) = layerLeadNode A := Fin.ext hp
      have hFll : F.coefficient (layerLeadNode A) (layerLeadNode A) = 0 :=
        F.triangular _ _ le_rfl
      rw [hpl]
      simp only [layerLeadPrefix, layerLeadCoeff, hp, if_true, Pi.sub_apply, hFll, sub_zero, hcast]
      ring
    · have hl_le : l.val ≤ (layerLeadNode A).val := Nat.lt_succ_iff.mp l.isLt
      have hlt' : (⟨l.val, lt_of_lt_of_le l.isLt hlt⟩ : Fin m) < layerLeadNode A := by
        rw [Fin.lt_def]
        exact Nat.lt_of_le_of_ne hl_le hp
      simp only [layerLeadPrefix, hp, if_false, Pi.sub_apply, lcLeadBefore hlt', hF, sub_zero]
      simp

theorem lcSupportSum (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (hlt : (layerLeadNode A).val + 1 ≤ m) (β : Fin (m + 3) → ℕ)
    (hM : (layerPresentation X C word Y κ d).Matches ((layerLeadNode A).val + 1) hlt
      (layerLeadPrefix A κ) β)
    (hβ : ∀ t : Fin (m + 3), t ≠ 0 → t ≠ 1 → β t = 0) : β 0 + β 1 = κ := by
  have hl := hM.2 ⟨(layerLeadNode A).val, Nat.lt_succ_self _⟩
  have hα : layerLeadPrefix A κ ⟨(layerLeadNode A).val, Nat.lt_succ_self _⟩ =
      layerLeadCoeff A * κ := by
    simp [layerLeadPrefix]
  have hl' : ∑ t : Fin (m + 3), (β t : ℝ) * layerExponent A t (layerLeadNode A) =
      layerLeadCoeff A * κ := by
    rw [← hα]
    exact hl
  rw [Fintype.sum_eq_add (0 : Fin (m + 3)) 1 (lcZeroNeOne m)
    (fun t ht => by rw [hβ t ht.1 ht.2]; simp)] at hl'
  rw [lcExponentZero, lcExponentOne] at hl'
  simp only [Pi.sub_apply, F.triangular (layerLeadNode A) (layerLeadNode A) le_rfl, sub_zero] at hl'
  have hA : layerLeadCoeff A ≠ 0 := (layerLeadCoeff_pos A).ne'
  have hL : (layerPrimary A).coefficient (layerLeadNode A) = layerLeadCoeff A := rfl
  rw [hL] at hl'
  have hsum : (((β 0 + β 1 : ℕ)) : ℝ) * layerLeadCoeff A = (κ : ℝ) * layerLeadCoeff A := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ hA hsum

theorem lcShiftProd (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) (ℓ : ℕ) :
    ∏ t : Fin (m + 3), (layerPresentation X C word Y κ d).shifted
        ((layerLeadNode A).val + 1) t x ^ lcBeta m κ ℓ t =
      (layerPresentation X C word Y κ d).shifted ((layerLeadNode A).val + 1) (0 : Fin (m + 3)) x ^
          (κ - ℓ) *
        (layerPresentation X C word Y κ d).shifted ((layerLeadNode A).val + 1) (1 : Fin (m + 3)) x ^
          ℓ := by
  rw [Fintype.prod_eq_mul (0 : Fin (m + 3)) 1 (lcZeroNeOne m)
    (fun t ht => by rw [lcBeta_other ht.1 ht.2, pow_zero])]
  rw [lcBeta_zero, lcBeta_one]

theorem lcPointAtTwo (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (x : ComplexSpace (n + k)) :
    ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x).1
        (2 : Fin (m + 3)) =
      1 / ((layerLeadCoeff A : ℂ) * flagScales E x (layerLeadNode A)) := by
  rw [lcPointAtFst X C word Y κ d _ x (2 : Fin (m + 3))]
  · exact lcLayerArgTwo X C word Y κ d x
  · rw [lcExponentTwo]
    intro hlt
    have hge := lcFlagFirstIndexGe (ν := F.coefficient (layerLeadNode A))
      (j := (layerLeadNode A).val + 1) (by omega) (by
        intro p hp
        have hpi : p ≤ layerLeadNode A := Fin.le_def.mpr (by omega)
        exact F.triangular _ _ hpi)
    omega

theorem lcExtractSum (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (word : List (Fin a))
    {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (hlt : (layerLeadNode A).val + 1 ≤ m) {x : ComplexSpace (n + k)}
    (hx : x ∈ (layerPresentation X C word Y κ d).extractDomain ((layerLeadNode A).val + 1)) :
    (layerPresentation X C word Y κ d).extract ((layerLeadNode A).val + 1) hlt
        (layerLeadPrefix A κ) x =
      ∑ ℓ ∈ Finset.range (κ + 1),
        smallTaylorCoeff (layerValue X C word Y κ d)
            ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x)
            (lcBeta m κ ℓ) *
          ∏ t : Fin (m + 3), (layerPresentation X C word Y κ d).shifted
            ((layerLeadNode A).val + 1) t x ^ lcBeta m κ ℓ t := by
  classical
  have hy : (layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x ∈
      layerRoom (B := B) Y := hx.2
  unfold FlagPresentation.extract
  refine (finsum_eq_sum_of_support_subset _ (s := (Finset.range (κ + 1)).image (lcBeta m κ)) ?_).trans ?_
  · intro β hβ
    rw [Finset.mem_coe]
    by_contra hcon
    rw [Finset.mem_image] at hcon
    push_neg at hcon
    apply Function.mem_support.mp hβ
    by_cases hM : (layerPresentation X C word Y κ d).Matches ((layerLeadNode A).val + 1) hlt
        (layerLeadPrefix A κ) β
    · rw [if_pos hM]
      by_cases hbad : ∃ t : Fin (m + 3), t ≠ 0 ∧ t ≠ 1 ∧ β t ≠ 0
      · obtain ⟨t, ht0, ht1, hβt⟩ := hbad
        have hEt : (layerPresentation X C word Y κ d).Early ((layerLeadNode A).val + 1) t := by
          by_contra hE
          exact hβt (hM.1 t hE)
        have hz : smallTaylorCoeff (layerPresentation X C word Y κ d).value
            ((layerPresentation X C word Y κ d).pointAt ((layerLeadNode A).val + 1) x) β = 0 :=
          lcTaylorZero X C word Y κ d hlt _ hy β ht0 ht1 hβt hEt
        rw [hz, zero_mul]
      · push_neg at hbad
        exfalso
        have hsum := lcSupportSum X C word Y κ d hlt β hM hbad
        apply hcon (β 1) (Finset.mem_range.mpr (by omega))
        funext t
        by_cases h0 : t = 0
        · subst h0
          rw [lcBeta_zero]
          omega
        by_cases h1 : t = 1
        · subst h1
          rw [lcBeta_one]
        · rw [lcBeta_other h0 h1, hbad t h0 h1]
    · rw [if_neg hM]
  · rw [Finset.sum_image ?_]
    · refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
      rw [if_pos (lcMatchesBeta X C word Y κ d hlt ℓ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))]
      rfl
    · intro ℓ₁ _ ℓ₂ _ h
      have h1 := congrFun h 1
      rwa [lcBeta_one, lcBeta_one] at h1

theorem lcAlgebra (Ar : ℝ) (Z Θ y2 q J : ℂ) (κ ℓ d : ℕ) (hℓ : ℓ ≤ κ)
    (hq : (Ar : ℂ) * Z * (1 + Θ) = q) (hy : y2 = 1 / ((Ar : ℂ) * Z)) :
    Complex.exp (-((Ar * κ : ℝ) : ℂ) * Z) *
        (J * (((Ar : ℂ) * (1 + Θ)) ^ ℓ * (y2 * (1 + Θ)⁻¹) ^ d) *
          ((Complex.exp ((Ar : ℂ) * Z) * Complex.exp (-q)) ^ (κ - ℓ) *
            (Complex.exp ((Ar : ℂ) * Z) * (Z * Complex.exp (-q))) ^ ℓ)) =
      Complex.exp (-(κ : ℂ) * q) * (q ^ ℓ * (J * (q⁻¹) ^ d)) := by
  obtain ⟨s, rfl⟩ : ∃ s, κ = s + ℓ := ⟨κ - ℓ, by omega⟩
  have hs : s + ℓ - ℓ = s := by omega
  rw [hs]
  have hyq : y2 * (1 + Θ)⁻¹ = q⁻¹ := by
    rw [hy, ← hq, mul_inv, one_div]
  have hpow : ((Ar : ℂ) * (1 + Θ)) ^ ℓ * Z ^ ℓ = q ^ ℓ := by
    rw [← mul_pow, ← hq]
    congr 1
    ring
  have hE : Complex.exp (-((Ar * ((s + ℓ : ℕ) : ℝ) : ℝ) : ℂ) * Z) *
      Complex.exp ((Ar : ℂ) * Z) ^ (s + ℓ) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hF : Complex.exp (-q) ^ (s + ℓ) = Complex.exp (-((s + ℓ : ℕ) : ℂ) * q) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hshift : (Complex.exp ((Ar : ℂ) * Z) * Complex.exp (-q)) ^ s *
      (Complex.exp ((Ar : ℂ) * Z) * (Z * Complex.exp (-q))) ^ ℓ =
      Complex.exp ((Ar : ℂ) * Z) ^ (s + ℓ) * Complex.exp (-q) ^ (s + ℓ) * Z ^ ℓ := by
    ring
  rw [hshift]
  have e1 : Complex.exp (-((Ar * ((s + ℓ : ℕ) : ℝ) : ℝ) : ℂ) * Z) *
        (J * (((Ar : ℂ) * (1 + Θ)) ^ ℓ * (y2 * (1 + Θ)⁻¹) ^ d) *
          (Complex.exp ((Ar : ℂ) * Z) ^ (s + ℓ) * Complex.exp (-q) ^ (s + ℓ) * Z ^ ℓ)) =
      (Complex.exp (-((Ar * ((s + ℓ : ℕ) : ℝ) : ℝ) : ℂ) * Z) *
          Complex.exp ((Ar : ℂ) * Z) ^ (s + ℓ)) *
        Complex.exp (-q) ^ (s + ℓ) * (((Ar : ℂ) * (1 + Θ)) ^ ℓ * Z ^ ℓ) * J *
          (y2 * (1 + Θ)⁻¹) ^ d := by
    ring
  rw [e1, hE, hF, hpow, hyq]
  ring

end LeadChildExtract

/- Proof sketch. Write `i := layerLeadNode A`, `q := flagComplexClock E (A.clockExpression 0) Y.clock x`, `P :=
layerPresentation X C word Y κ d`. Early arguments at band `i + 1` are those of first index `i`: `ζ` (index 0,
exponent `c`, `c_l = 0` for `l < i`, `c_i = A₀`), `Z_i ζ` (index 1, exponent `c - F_i`, `F_i` vanishes at nodes `≤ i`),
and the unused ratio slots (exponent `c`); `h₀` and the used ratios have first index `> i` (`F_i`, `F_i - F_l` with
`l > i` vanish at nodes `≤ i`; `layerInverseIndex A > i`). All clock nodes are dependent
(`PrimaryCombination.primary_logs`). Matching multi-indices at prefix `layerLeadPrefix A κ` are those with
`β₀ + β₁ + ∑_unused β_u = κ`; `layerValue κ d` does not depend on unused slots and is, in `(y₀, y₁)`, the homogeneous
polynomial `∑_ℓ c(κ,ℓ,d)(w) y₀^{κ-ℓ} (A₀ y₁ (1+Θ))^ℓ (y₂ (1+Θ)⁻¹)^d` (`Θ` reads only ratio slots and `y₂`), so its
small Taylor coefficient at `(κ-ℓ, ℓ, 0…)` is `c(κ,ℓ,d)(w) A₀^ℓ (1+Θ)^ℓ (y₂/(1+Θ))^d` and vanishes for the other
matching indices (`smallTaylorCoeff` of a polynomial: `multiTaylorCoefficient_eval`-type computation, or direct
`iteratedFDeriv` of monomials). With `FlagPresentation.extract_eq_sum` and the shifted powers:
`exp (-A₀ Z_i) shifted(ζ) = argument ζ = exp (-q)` (exponent `c` vanishes before `i`: `flagShiftFrom E 0 = flagShiftFrom E i`,
then split off node `i`), `exp (-A₀ Z_i) shifted(Z_i ζ) = Z_i exp (-q)` (`Z_i = exp (F_i · Z + B_i)`, `flagScaleVector`
fixed point at a dependent node), and the late arguments at their actual values give `A₀ Z_i (1 + Θ) = q` and
`y₂ = 1/(A₀ Z_i)` (`layerArgument_two_eq`), hence `(y₂ (1+Θ)⁻¹) = q⁻¹`. Collect. -/
/-- At the leading band the extracted exponential of a charge child times its extraction is the charge-`κ`,
inverse-degree-`d` part of the derived charge description at the actual clock. Source: `07-regular.tex:449–476`. -/
theorem layer_lead_child_identity (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) {A : PrimitiveFlagMap (.layer S C) D} (Y : LayerChartData A E) (κ d : ℕ)
    (hlt : (layerLeadNode A).val + 1 ≤ m) {x : ComplexSpace (n + k)}
    (hx : x ∈ (layerPresentation X C word Y κ d).extractDomain ((layerLeadNode A).val + 1)) :
    Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) * flagScales E x (layerLeadNode A)) *
        (layerPresentation X C word Y κ d).extract ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) x =
      Complex.exp (-(κ : ℂ) * flagComplexClock E (A.clockExpression 0) Y.clock x) *
        ∑ ℓ ∈ Finset.range (κ + 1), flagComplexClock E (A.clockExpression 0) Y.clock x ^ ℓ *
          (layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y (complexOrdinaryPart x)) *
            (flagComplexClock E (A.clockExpression 0) Y.clock x)⁻¹ ^ d) := by
  rw [lcExtractSum X C word Y κ d hlt hx, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun ℓ hℓ => ?_)
  have hℓle : ℓ ≤ κ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [lcTaylorTermGen X C word Y κ d ((layerPresentation X C word Y κ d).pointAt
      ((layerLeadNode A).val + 1) x) hx.2 ℓ hℓ, lcShiftProd X C word Y κ d x ℓ,
    lcShiftedZero X C word Y κ d x, lcShiftedOne X C word Y κ d x]
  exact lcAlgebra (layerLeadCoeff A) _ _ _ _ _ κ ℓ d hℓle (lcThetaLead X C word Y κ d x)
    (lcPointAtTwo X C word Y κ d x)

end Hilbert16.OneRateLayers
