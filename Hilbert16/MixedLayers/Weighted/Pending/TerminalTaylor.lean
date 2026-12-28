import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # Finite terminal extraction and Taylor coefficient estimates

Source: `08-mixed.tex:1240–1246,1375–1400`; `07-regular.tex:478–509`. -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A nonzero real vector has its first index below its length. -/
private theorem leafBall_flagFirstIndex_lt {p : ℕ} (ν : Space p) (i : Fin p) (hi : ν i ≠ 0) :
    flagFirstIndex ν < p := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, by simpa using hi⟩
  have hff : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex, dif_pos hex]
  rw [hff]
  exact lt_of_le_of_lt (Nat.find_min' hex ⟨i.isLt, by simpa using hi⟩) i.isLt

/-- A lexicographically positive exponent vector is nonzero, so its first index is below its length. -/
private theorem leafBall_early_of_pos {p : ℕ} (ν : Space p) (hν : 0 < exponentOfCoordinates p ν) :
    flagFirstIndex ν < p := by
  classical
  by_contra hcon
  have hz : ∀ i : Fin p, ν i = 0 := by
    intro i
    by_contra hi
    exact hcon (leafBall_flagFirstIndex_lt ν i hi)
  have h0 : ν = 0 := by
    funext i
    simp [hz i]
  rw [h0, exponentOfCoordinates_zero] at hν
  exact lt_irrefl _ hν

/-- At the full band every small argument is extracted, so the extraction at the point `(w, 0)` is a
finite sum of Taylor coefficients of the value at `(0, w)` times the factors at `w`. -/
theorem terminalTaylor_extract_eq {Cc : RealFlagCoordinates F n b} {E : FlagChartExtension Cc}
    (P : FlagPresentation E) (e : Space m) (hfin : {β | P.Matches m le_rfl e β}.Finite)
    (w : ComplexSpace n) :
    P.extract m le_rfl e (Fin.append w (0 : ComplexSpace k)) =
      ∑ β ∈ hfin.toFinset, smallTaylorCoeff P.value (0, w) β * ∏ t, P.factor t w ^ β t := by
  classical
  have hEarly : ∀ t, P.Early m t := fun t =>
    leafBall_early_of_pos (P.exponent t) (P.exponent_positive t)
  have hcx : complexOrdinaryPart (Fin.append w (0 : ComplexSpace k)) = w := by
    funext j
    simp [complexOrdinaryPart, Fin.append_left]
  have hl : ∀ l : Fin m, ¬ (m ≤ l.val) := fun l => not_le.mpr l.isLt
  have hpt : P.pointAt m (Fin.append w (0 : ComplexSpace k)) = (0, w) := by
    simp [FlagPresentation.pointAt, hEarly, hcx]
    rfl
  have hsh : ∀ t, P.shifted m t (Fin.append w (0 : ComplexSpace k)) = P.factor t w := by
    intro t
    simp [FlagPresentation.shifted, flagShiftFrom, hl, hcx]
  unfold FlagPresentation.extract
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · apply Finset.sum_congr rfl
    intro β hβ
    have hM : P.Matches m le_rfl e β := (Set.Finite.mem_toFinset hfin).mp hβ
    rw [if_pos hM, hpt]
    simp only [hsh]
  · intro β hβ
    rw [Function.mem_support] at hβ
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    by_contra hM
    exact hβ (if_neg hM)

/-- The mixed slice directions of a word in the slot space. -/
private def leafBallSliceDirs {p n : ℕ} (wd : List (Fin p)) :
    Fin wd.length → (Fin p → ℂ) × ComplexSpace n :=
  fun r => ((Pi.single (wd.get r) (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))

private theorem leafBallSliceDirs_cons_zero {p n : ℕ} (i : Fin p) (wd : List (Fin p)) :
    leafBallSliceDirs (n := n) (i :: wd) 0 =
      ((Pi.single i (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
  simp [leafBallSliceDirs]

private theorem leafBallSliceDirs_cons_tail {p n : ℕ} (i : Fin p) (wd : List (Fin p)) :
    Fin.tail (leafBallSliceDirs (n := n) (i :: wd)) = leafBallSliceDirs wd := by
  funext r
  change leafBallSliceDirs (n := n) (i :: wd) r.succ = leafBallSliceDirs wd r
  simp [leafBallSliceDirs]

/-- The complex profile jet of a slice is the iterated derivative along the slot directions. -/
private theorem leafBall_slice_iterated {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    (c : ComplexSpace n) (wd : List (Fin p)) {X : ComplexSpace p}
    (hX : (X, c) ∈ room) :
    Elimination.complexProfileJet wd (fun Z => v (Z, c)) X =
      iteratedFDeriv ℂ wd.length v (X, c) (leafBallSliceDirs wd) := by
  induction wd generalizing X with
  | nil =>
      simp [Elimination.complexProfileJet, iteratedFDeriv_zero_apply]
  | cons i rest ih =>
      have hopen : IsOpen {Z : ComplexSpace p | (Z, c) ∈ room} :=
        hroom.preimage (Continuous.prodMk continuous_id continuous_const)
      have hAt : ContDiffAt ℂ ((rest.length + 1 : ℕ) : WithTop ℕ∞) v (X, c) :=
        (hv (X, c) hX).contDiffAt
      have hdiff : DifferentiableAt ℂ (iteratedFDeriv ℂ rest.length v) (X, c) :=
        hAt.differentiableAt_iteratedFDeriv
          (by exact_mod_cast (show rest.length < rest.length + 1 by omega))
      have hev : Elimination.complexProfileJet rest (fun Z => v (Z, c)) =ᶠ[nhds X]
          fun Z => iteratedFDeriv ℂ rest.length v (Z, c) (leafBallSliceDirs rest) := by
        filter_upwards [hopen.mem_nhds hX] with Z hZ
        exact ih hZ
      rw [Hilbert16.AdditivePrimitives.complexProfileJet_cons,
        Hilbert16.AdditivePrimitives.coordDeriv, hev.fderiv_eq]
      let g : (Fin p → ℂ) × ComplexSpace n → ℂ :=
        fun y => iteratedFDeriv ℂ rest.length v y (leafBallSliceDirs rest)
      have hg : DifferentiableAt ℂ g (X, c) :=
        hdiff.continuousMultilinear_apply_const (leafBallSliceDirs rest)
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
        hdiff.iteratedFDeriv_succ_apply_left' (m := leafBallSliceDirs (n := n) (i :: rest))
      rw [leafBallSliceDirs_cons_zero, leafBallSliceDirs_cons_tail] at hsucc
      dsimp only [g] at hchain
      rw [hchain]
      exact hsucc.symm

/-- The small Taylor coefficient of a function on the slot space is the profile jet of its slice
divided by the factorials. -/
private theorem leafBall_smallTaylorCoeff_eq_profileJet {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {X : ComplexSpace p} {c : ComplexSpace n} (hX : (X, c) ∈ room) (β : Fin p → ℕ) :
    smallTaylorCoeff v (X, c) β =
      Elimination.complexProfileJet (multiIndexList β) (fun Z => v (Z, c)) X /
        ∏ t, ((β t).factorial : ℂ) := by
  unfold smallTaylorCoeff
  rw [leafBall_slice_iterated hroom hv c (multiIndexList β) hX]
  rfl

/-- The small Taylor coefficients are analytic in the ordinary inputs on the room. -/
theorem terminalTaylor_smallTaylorCoeff_analytic {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)}
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room) (β : Fin p → ℕ) :
    AnalyticOnNhd ℂ (fun y => smallTaylorCoeff v y β) room := by
  intro y hy
  unfold smallTaylorCoeff
  apply AnalyticAt.div_const
  exact ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin (multiIndexList β).length =>
      (Fin p → ℂ) × ComplexSpace n) ℂ (leafBallSliceDirs (multiIndexList β))).analyticAt _).comp
    (hv.iteratedFDeriv (multiIndexList β).length y hy)

/-- Cauchy bound for the small Taylor coefficients on a polydisc in the slot variables about the
zero slots, with the ordinary input fixed. -/
theorem terminalTaylor_smallTaylorCoeff_norm_le {p n : ℕ}
    {room : Set ((Fin p → ℂ) × ComplexSpace n)} (hroom : IsOpen room)
    {v : (Fin p → ℂ) × ComplexSpace n → ℂ} (hv : AnalyticOnNhd ℂ v room)
    {c : ComplexSpace n} {ρ' M : ℝ} (hρ : 0 < ρ')
    (hpoly : ∀ Y : Fin p → ℂ, (∀ t, ‖Y t‖ ≤ ρ') → (Y, c) ∈ room ∧ ‖v (Y, c)‖ ≤ M)
    (β : Fin p → ℕ) :
    ‖smallTaylorCoeff v (0, c) β‖ ≤ M * ∏ t, (ρ')⁻¹ ^ β t := by
  have hmem : ((0 : Fin p → ℂ), c) ∈ room := (hpoly 0 (fun t => by simp [hρ.le])).1
  have hU : ∀ Y : ComplexSpace p, (∀ t, ‖Y t - (0 : ComplexSpace p) t‖ ≤ ρ') →
      Y ∈ {X : ComplexSpace p | (X, c) ∈ room} := by
    intro Y hY
    exact (hpoly Y (fun t => by simpa using hY t)).1
  have hM : ∀ Y : ComplexSpace p, (∀ t, ‖Y t - (0 : ComplexSpace p) t‖ ≤ ρ') →
      ‖(fun X : ComplexSpace p => v (X, c)) Y‖ ≤ M := by
    intro Y hY
    exact (hpoly Y (fun t => by simpa using hY t)).2
  have hf : AnalyticOnNhd ℂ (fun X : ComplexSpace p => v (X, c)) {X : ComplexSpace p | (X, c) ∈ room} := by
    have hφ : AnalyticOnNhd ℂ (fun X : ComplexSpace p => (X, c))
        {X : ComplexSpace p | (X, c) ∈ room} :=
      AnalyticOnNhd.prod analyticOnNhd_id analyticOnNhd_const
    exact hv.comp hφ (fun X hX => hX)
  have hdiv := norm_complexProfileJet_div_factorial_le (c := (0 : ComplexSpace p))
    (r := fun _ => ρ') hf (fun _ => hρ) hU hM β
  rw [leafBall_smallTaylorCoeff_eq_profileJet hroom hv hmem β]
  exact hdiv


end Hilbert16.MixedLayers
