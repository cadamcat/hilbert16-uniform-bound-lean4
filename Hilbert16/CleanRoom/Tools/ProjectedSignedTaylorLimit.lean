import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JetsNear
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.PromotionDerivativeTracking
import Hilbert16.CleanRoom.Tools.PromotionTaylorTerms
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingPartials
import Hilbert16.CleanRoom.VisibleExit
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The signed negligible-center Taylor limit in the original coordinates

Use the actual pulled-back zero-derivative center and the original
physical hit on its independent ordinary line. The lower terms are
controlled by the even sum at the center, and the top derivative is
read from the leading ordinary germ. Source:
`05-elimination.tex:733–743,766–790,836–865`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Endpoint source} {r l parent : ℕ} {z : Fin Y.n}

private theorem coordinateLine_endpoint {d : ℕ} (j : Fin d) (x y : Space d)
    (same : ∀ i, i ≠ j → x i = y i) : coordinateLine j x 1 (y j - x j) = y := by
  funext i
  by_cases eq : i = j
  · subst i; simp [coordinateLine,smul_eq_mul] <;> ring
  · simp [coordinateLine,smul_eq_mul,Pi.single_eq_of_ne eq,same i eq]

private theorem coordinateLine_mem_segment {d : ℕ} (j : Fin d) (x y : Space d)
    (same : ∀ i, i ≠ j → x i = y i) {t : ℝ} (mem : t ∈ uIcc 0 (y j-x j)) :
    coordinateLine j x 1 t ∈ segment ℝ x y := by
  let h := y j-x j
  change t ∈ uIcc 0 h at mem
  by_cases zero : h = 0
  · have eq : t = 0 := by simpa [zero] using mem
    subst t
    simpa [coordinateLine] using left_mem_segment ℝ x y
  · have bounds : 0 ≤ t/h ∧ t/h ≤ 1 := by
      rcases lt_or_gt_of_ne zero with neg | pos
      · have ho : t ∈ Icc h 0 := by simpa [uIcc_of_ge neg.le] using mem
        exact ⟨div_nonneg_of_nonpos ho.2 neg.le,(div_le_iff_of_neg neg).mpr (by simpa using ho.1)⟩
      · have ho : t ∈ Icc 0 h := by simpa [uIcc_of_le pos.le] using mem
        exact ⟨div_nonneg ho.1 pos.le,(div_le_iff₀ pos).mpr (by simpa using ho.2)⟩
    refine ⟨1-t/h,t/h,sub_nonneg.mpr bounds.2,bounds.1,by ring,?_⟩
    rw [← coordinateLine_endpoint j x y same]
    unfold coordinateLine
    change (1-t/h) • x + (t/h) • (x + h • ((1 : ℝ) • Pi.single j (1:ℝ))) = _
    rw [smul_add,smul_smul,div_mul_cancel₀ _ zero,← add_assoc,← add_smul,sub_add_cancel,one_smul]

/-- The order and nonzero limit of the original normalized scalar
follow from the actual center sum and signed transverse derivative. -/
theorem signed_limit_of_projected_line
    (normalized : Y.NormalizedDirection parent z r) (large : 1 < r)
    (multiple : ∀ i, 1 ≤ i → i ≤ r → i ∣ l) (lpos : 0 < l)
    (s : ℕ → ℕ) (hs : StrictMono s) (x : ℕ → Space (Y.n+Y.k))
    (track : Tracks Y.anchors.point Y.b x s)
    (inside : ∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain)
    (same : ∀ a i, i ≠ Fin.castAdd Y.k z → x a i = Y.anchors.point (s a) i)
    (ρ : NumericalWidth)
    (gap : ∀ a, ambientJet (List.replicate (r-1) (Fin.castAdd Y.k z))
      (Y.slots (Fin.last Y.d)).value (x a) = 0)
    (center : ∀ᶠ a in atTop,
      Y.history.value ((PacketFormula.base (Fin.last Y.d)).centerSum z r l (r-1)) (x a) ≤ ρ.value a ^ (2*(2*l)))
    (w : ℕ → ℝ) (width : ∀ a, |w a| = ρ.value a)
    (input : ∀ a, derivativeValues Y z r (s a) = w a) :
    ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun a => Y.samples (Fin.last Y.d) (s a) / w a ^ r) atTop (𝓝 c) := by
  let j := Fin.castAdd Y.k z
  let y := Y.anchors.point ∘ s
  let f := (Y.slots (Fin.last Y.d)).value
  let G := fun a t => f (coordinateLine j (x a) 1 t)
  let h := fun a => y a j - x a j
  have atEnd (a : ℕ) : coordinateLine j (x a) 1 (h a) = y a :=
    coordinateLine_endpoint j _ _ (same a)
  have free : ∀ᶠ a in atTop, y a ∈ frozenSlice id x a := by
    apply Eventually.of_forall
    intro a i
    apply (same a _ ?_).symm
    intro eq
    have e := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Fin.val_castAdd] at e
    omega
  have near : Tendsto (fun a => y a-x a) atTop (𝓝 0) := by
    simpa only [y,Function.comp_apply,neg_sub,neg_zero] using (track.tendsto_sub Y.anchors.ordinary_converges).neg
  have small : Tendsto h atTop (𝓝 0) := (continuous_apply j).continuousAt.tendsto.comp near
  obtain ⟨rad,K,hrad,hK,jets⟩ := Y.history.words_near (.base (Fin.last Y.d)) rfl
    (Y.history.positive _) (r+1) 1
  have geometry := track.segment_near inside free near hrad
  have seg : ∀ᶠ a in atTop, ∃ U : Set ℝ, IsOpen U ∧ AnalyticOnNhd ℝ (G a) U ∧
      uIcc 0 (h a) ⊆ U ∧ ∀ t ∈ uIcc 0 (h a), |iteratedDeriv (r+1) (G a) t| ≤ K := by
    filter_upwards [geometry,hs.tendsto_atTop.eventually jets] with a hg hj
    let line := coordinateLine j (x a) 1
    let U := line ⁻¹' (Y.slots (Fin.last Y.d)).core.realDomain
    have lineAn (t : ℝ) : AnalyticAt ℝ line t := by unfold line coordinateLine; fun_prop
    have insideLine (t : ℝ) (ht : t ∈ uIcc 0 (h a)) : line t ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.slot_domain]
      exact (hg _ (coordinateLine_mem_segment j _ _ (same a) ht)).1
    refine ⟨U, (Y.slots (Fin.last Y.d)).core.realDomain_open.preimage
      (continuous_iff_continuousAt.mpr fun t => (lineAn t).continuousAt),
      fun t ht => ((Y.slots (Fin.last Y.d)).analytic _ ht).comp (lineAn t),insideLine,?_⟩
    intro t ht
    rw [VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (insideLine t ht))]
    have hb := hg _ (coordinateLine_mem_segment j _ _ (same a) ht)
    exact hj _ (insideLine t ht) hb.2.1 hb.2.2 _ (by simp)
  have atCenter (i : ℕ) : ∀ᶠ a in atTop, iteratedDeriv i (G a) 0 = ambientJet (List.replicate i j) f (x a) := by
    filter_upwards [inside] with a ha
    have raw : coordinateLine j (x a) 1 0 ∈ (Y.slots (Fin.last Y.d)).core.realDomain := by
      rw [Y.history.slot_domain]
      change coordinateLine j (x a) 1 0 ∈ Y.field.core.realDomain
      simpa [coordinateLine] using ha
    simpa only [G,coordinateLine,zero_smul,add_zero] using VisibleCenter.line_derivative f j (x a) 0 i
      ((Y.slots (Fin.last Y.d)).analytic _ raw)
  have atPhysical (i : ℕ) (a : ℕ) : iteratedDeriv i (G a) (h a) = ambientJet (List.replicate i j) f (y a) := by
    calc iteratedDeriv i (G a) (h a) = ambientJet (List.replicate i j) f (coordinateLine j (x a) 1 (h a)) :=
      VisibleCenter.line_derivative f j _ _ _ ((Y.slots (Fin.last Y.d)).analytic _ (by rw [atEnd a,Y.history.slot_domain]; exact Y.anchors.admissible _))
    _ = _ := congrArg (ambientJet (List.replicate i j) f) (atEnd a)
  obtain ⟨_,g,an,coeff,_,top⟩ := normalized
  let gtop := ambientJet (List.replicate r z) g Y.b
  have gne : gtop ≠ 0 := by dsimp [gtop]; rwa [ambientJet_replicate an]
  have gLim := Y.history.derivative_power_tracking (Fin.last Y.d) z g an coeff r track inside
  have readDeriv (i : ℕ) (v : Space (Y.n+Y.k)) :
      Y.history.value ((PacketFormula.deriv z)^[i] (.base (Fin.last Y.d))) v = ambientJet (List.replicate i j) f v := by
    exact congrFun (PacketFormula.eval_iterate_deriv (.base (Fin.last Y.d)) z
      (fun j => (Y.slots j).value) Y.field.scale i) v
  have topLim : Tendsto (fun a => iteratedDeriv r (G a) 0) atTop (𝓝 gtop) := by
    apply gLim.congr'
    filter_upwards [atCenter r] with a ha
    rw [ha,← readDeriv]
  have lowerPositive (i : ℕ) (hi : i < r-1) : Tendsto (fun a => iteratedDeriv i (G a) 0 / ρ.value a ^ (r-i)) atTop (𝓝 0) := by
    have est := PacketFormula.lower_terms_of_coarse (.base (Fin.last Y.d)) z multiple lpos ρ.positive ρ.tends_zero center i hi
    apply est.congr'
    filter_upwards [atCenter i] with a ha
    rw [ha]
    rfl
  have lower (i : ℕ) (hi : i < r-1) : Tendsto (fun a => iteratedDeriv i (G a) 0 / w a ^ (r-i)) atTop (𝓝 0) := by
    have bound := (lowerPositive i hi).norm
    rw [norm_zero] at bound
    apply squeeze_zero_norm' _ bound
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_pow,abs_pow,width,abs_of_pos (ρ.positive a)]
  have wNZ (a : ℕ) : w a ≠ 0 := by
    intro zero
    have positive := ρ.positive a
    rw [← width a,zero,abs_zero] at positive
    exact (lt_irrefl _ positive)
  have inputLim : Tendsto (fun a => iteratedDeriv (r-1) (G a) (h a) / w a) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr
    intro a
    rw [atPhysical,← readDeriv]
    change 1 = derivativeValues Y z r (s a) / w a
    rw [input,div_self (wNZ a)]
  obtain ⟨N,hn⟩ := eventually_atTop.mp (inside.and (atCenter (r-1)))
  let v (a : ℕ) := a+N
  have hv : StrictMono v := fun _ _ hab => Nat.add_lt_add_right hab _
  have hitGap (a : ℕ) : iteratedDeriv (r-1) (G (v a)) 0 = 0 :=
    (hn _ (Nat.le_add_left _ _)).2.trans (gap _)
  obtain ⟨limit,_⟩ := VisibleCenter.promotion_exit large (G ∘ v) (h ∘ v) (fun _ => 0) (w ∘ v)
    (hv.tendsto_atTop.eventually seg) hitGap (by simpa only [sub_zero] using small.comp hv.tendsto_atTop)
    (inputLim.comp hv.tendsto_atTop) one_ne_zero gne (topLim.comp hv.tendsto_atTop)
    (fun i hi => (lower i hi).comp hv.tendsto_atTop)
  let c := gtop * (gtop⁻¹ * 1) ^ r / (r.factorial : ℝ)
  refine ⟨c,div_ne_zero (mul_ne_zero gne (pow_ne_zero _ (mul_ne_zero (inv_ne_zero gne) one_ne_zero)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),?_⟩
  apply (tendsto_add_atTop_iff_nat N).mp
  apply limit.congr
  intro a
  change G (v a) (h (v a)) / w (v a) ^ r = _
  rw [show G (v a) (h (v a)) = f (y (v a)) from congrArg f (atEnd _)]
  rfl

#print axioms signed_limit_of_projected_line

end Hilbert16.CleanRoom.InductionCases
