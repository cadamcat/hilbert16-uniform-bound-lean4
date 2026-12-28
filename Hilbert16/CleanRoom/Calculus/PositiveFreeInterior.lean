import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Positive.EarliestFreeDerivative
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.OrdinaryCoefficientFreeJet
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveJetsInterior
import Hilbert16.CleanRoom.Calculus.PositiveRootSides
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.ScaleModulusNumerical
import Hilbert16.PackageProofs.TerminalIsolation.CentralGeometry
import Hilbert16.Retest.FormalArray
/-! # Free decay on the usable bands from the free decay inside the contours

After a free derivative of earliest free index `l`, the zero-prefix raws of the bands up to the node of `l` decay
against every power of the free scale. Inside the contours this is the separation estimate. On the owning fringe of a
band `j` the gap to the next zero-prefix raw is exponentially small in the scale of band `j`, which beats every power
of the free scale since the logarithms are ordered; the next raw decays inside its own contours when its band is still
at most the node of `l`, and otherwise does not depend on the free input `l` at all, nor does the ordinary
exponent-zero germ. Source: `04-calculus.tex:577–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The jets of a function invariant along one coordinate are invariant along it. -/
theorem jet_translate_of_invariant {d : ℕ} (h : ComplexSpace d → ℂ) (idx : Fin d)
    (invariant : ∀ y (t : ℂ), h (y + Pi.single idx t) = h y)
    (word : List (ComplexDerivativeSlot d)) (offset : ComplexSpace d) (fixed : ∀ i, i ≠ idx → offset i = 0) :
    ∀ x, complexIndependentJet word h (x + offset) = complexIndependentJet word h x := by
  induction word with
  | nil =>
    intro x
    have single : offset = Pi.single idx (offset idx) := by
      funext i
      by_cases hi : i = idx
      · subst hi
        simp
      · rw [fixed i hi, Pi.single_eq_of_ne hi]
    change h (x + offset) = h x
    rw [single]
    exact invariant x _
  | cons slot rest ih =>
    rcases slot with ⟨index, imaginary⟩
    intro x
    let g := complexIndependentJet rest h
    have translated : (fun y => g (y + offset)) = g := funext ih
    change fderiv ℝ g (x + offset) (Pi.single index (if imaginary then Complex.I else 1)) =
      fderiv ℝ g x (Pi.single index (if imaginary then Complex.I else 1))
    rw [← fderiv_comp_add_right offset, translated]

/-- A jet with a slot along a coordinate of invariance vanishes. -/
theorem jet_eq_zero_of_invariant {d : ℕ} (h : ComplexSpace d → ℂ) (idx : Fin d)
    (invariant : ∀ y (t : ℂ), h (y + Pi.single idx t) = h y)
    (word : List (ComplexDerivativeSlot d)) (slot : ∃ s ∈ word, s.1 = idx) :
    complexIndependentJet word h = 0 := by
  induction word with
  | nil => simp at slot
  | cons slot' rest ih =>
    rcases slot' with ⟨index, imaginary⟩
    obtain ⟨s, inWord, hs⟩ := slot
    rcases List.mem_cons.mp inWord with here | later
    · subst here
      change index = idx at hs
      subst hs
      funext x
      let g := complexIndependentJet rest h
      let direction : ComplexSpace d := Pi.single index (if imaginary then Complex.I else 1)
      change fderiv ℝ g x direction = 0
      by_cases smooth : DifferentiableAt ℝ g x
      · have line : (fun t : ℝ => g (x + t • direction)) = fun _ => g x := by
          funext t
          apply jet_translate_of_invariant h index invariant rest
          intro i hi
          simp [direction, Pi.single_eq_of_ne hi]
        have slope : HasLineDerivAt ℝ g (fderiv ℝ g x direction) x direction :=
          smooth.hasFDerivAt.hasLineDerivAt direction
        change HasDerivAt (fun t : ℝ => g (x + t • direction)) (fderiv ℝ g x direction) 0 at slope
        rw [line] at slope
        rw [← slope.deriv, deriv_const]
      · rw [fderiv_zero_of_not_differentiableAt smooth]
        rfl
    · have hrest := ih ⟨s, later, hs⟩
      funext x
      change fderiv ℝ (complexIndependentJet rest h) x _ = 0
      rw [hrest]
      simp

/-- A raw of a level after the node of a free input has vanishing jets with a slot along that free input.
Source: `04-calculus.tex:101–109,588–592`. -/
theorem raw_jet_eq_zero_of_later {R : PacketRequest m n k b} {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (α : PacketLabel m) (l : Fin k) (later : (F.freeNode l).val < α.1.val)
    (word : List (ComplexDerivativeSlot (n + k))) (slot : ∃ imaginary, (Fin.natAdd n l, imaginary) ∈ word)
    {z : ℂ} (hz : z ∈ E.domain sign α) : (E.raw sign α).jet word z = 0 := by
  obtain ⟨r, jets⟩ := (E.raw sign α).sample_representative hz
  rw [jets word]
  let g := C.raw sign α
  let x₀ := T.input z
  let idx : Fin (n + k) := Fin.natAdd n l
  let h : ComplexSpace (n + k) → ℂ := fun x => g.value r.representative (Function.update x idx (x₀ idx))
  obtain ⟨ε, εpos, ball⟩ := Metric.isOpen_iff.mp (g.domain_open r.representative) x₀ r.contains
  have near : g.value r.representative =ᶠ[𝓝 x₀] h := by
    filter_upwards [Metric.ball_mem_nhds x₀ εpos] with x hx
    have hy : Function.update x idx (x₀ idx) ∈ Metric.ball x₀ ε := by
      refine Metric.mem_ball.mpr (lt_of_le_of_lt ?_ (Metric.mem_ball.mp hx))
      refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      by_cases hi : i = idx
      · subst hi
        simp
      · rw [Function.update_of_ne hi]
        exact dist_le_pi_dist x x₀ i
    refine C.raw_independent sign α r.representative x _ (ball hx) (ball hy) (fun j => ?_) (fun j hj => ?_)
    · have distinct : Fin.castAdd k j ≠ idx := by
        intro eq
        have := congrArg Fin.val eq
        simp only [Fin.val_castAdd, Fin.val_natAdd, idx] at this
        omega
      rw [Function.update_of_ne distinct]
    · have distinct : Fin.natAdd n j ≠ idx := by
        intro eq
        have values := congrArg Fin.val eq
        simp only [Fin.val_natAdd, idx] at values
        have same : j = l := Fin.ext (by omega)
        subst same
        have depth : α.1.val ≤ (F.freeNode j).val := hj
        omega
      rw [Function.update_of_ne distinct]
  rw [(Hilbert16.Blueprint.complexIndependentJet_eventuallyEq near word).eq_of_nhds]
  obtain ⟨imaginary, mem⟩ := slot
  refine congrFun (jet_eq_zero_of_invariant h idx (fun y t => ?_) word ⟨(idx, imaginary), mem, rfl⟩) x₀
  change g.value r.representative (Function.update (y + Pi.single idx t) idx (x₀ idx)) =
    g.value r.representative (Function.update y idx (x₀ idx))
  congr 1
  funext i
  by_cases hi : i = idx
  · subst hi
    simp
  · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]

#print axioms jet_eq_zero_of_invariant
#print axioms raw_jet_eq_zero_of_later

/-- Where the logarithm comparisons with one more buffer power are ready, the real part of the band scale is at least
the square of the band logarithm, and the logarithm is at least `X`. Source: `02-flags.tex:602–630`. -/
theorem scale_ge_sq_of_logScaleThreshold {R : PacketRequest m n k b} (T : PacketTest F n b R) {N : ℕ}
    (hbuf : T.geometry.bufferPower ≤ N) (X : ℝ) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hr : (logScaleThreshold m (N + 1) X).Ready T.path z.re) :
    X ≤ T.path.referenceLog j z.re ∧
      (T.path.referenceLog j z.re) ^ 2 ≤ ((T.geometry.determination sign j).scale j z).re := by
  set f := T.path.referenceLog j z.re with hf
  have href : 1 < f := T.geometry.reference_positive sign j j z.re hz.1
  have hge := hr _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  change max X (((N + 1 + 1 : ℕ) : ℝ) + ((N + 1 + 1 : ℕ) : ℝ) * ((N + 1 + 1 : ℕ) : ℝ) *
    (((N + 1 + 1 : ℕ) : ℝ) + 1)) ≤ f at hge
  have hexp : (1 + f) ^ (N + 1 + 1) ≤ T.path.scale j z.re :=
    Hilbert16.ExponentialMonomial.one_add_pow_le_exp_of_ge (N + 1 + 1) (by linarith) ((le_max_right _ _).trans hge)
  have hbase : 1 ≤ 1 + f := by linarith
  have hpow : (1 + f) ^ T.geometry.bufferPower * (1 + f) ^ 2 ≤ (1 + f) ^ (N + 1 + 1) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hbase (by omega)
  have hden : 0 < (1 + f) ^ T.geometry.bufferPower := pow_pos (by linarith) _
  have hdiv : (1 + f) ^ 2 ≤ T.path.scale j z.re / (1 + f) ^ T.geometry.bufferPower := by
    rw [le_div_iff₀ hden]
    nlinarith
  refine ⟨(le_max_left _ _).trans hge, ?_⟩
  nlinarith [T.geometry.retained_buffer sign j j z le_rfl hz]

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Inside the contours, on or above the real ray, after a free derivative of earliest free index `l`, the zero-prefix raws of the bands up to the
node of `l` decay against every power of the free scale. Source: `04-calculus.tex:577–605`. -/
def ZeroPrefixFreeDecayInside (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (fixed : Option ℝ := none) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l →
      ∀ weight η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L : AngularAccuracyLead fixed), CommonFar A H ∧
        ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z,
          z ∈ usablePacketBand (O.family.test i) sign j →
          z ∉ ((O.family.test i).geometry.room sign j).fringe → 0 ≤ signedHeight sign z →
          ForwardTarget A far i z → AngularAccuracyLead.value fixed L ≤ familyLead A i z → H.Ready (A.test i).path z.re →
          Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η

/-- The free decay on the usable bands, from the free decay inside the contours, the gaps and the presence of the next
zero-prefix raws. Source: `04-calculus.tex:577–605`. -/
theorem zeroPrefixFreeDecay_of_insideUsingOn {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    {fixed : Option ℝ}
    (inside : ZeroPrefixFreeDecayInside asked O fixed) 
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on)
    (past : ∀ (L : AngularAccuracyLead fixed) i z, max 0 (AngularAccuracyLead.value fixed L) ≤ familyLead A i z → on i z)
    (presence : ZeroPrefixPresence O) : ZeroPrefixFreeDecay asked O fixed := by
  obtain ⟨far₁, c₁, dec⟩ := inside
  obtain ⟨M₂, p, far₂, M₂pos, ppos, c₂, gap⟩ := gaps
  obtain ⟨far₀, c₀, _, dom₀, next₀⟩ := presence
  refine ⟨⟨far₁.comparisons ++ (far₂.comparisons ++ far₀.comparisons)⟩, c₁.append (c₂.append c₀),
    fun word hword l earliest weight η hη => ?_⟩
  obtain ⟨H₁, L₁, cH₁, small₁⟩ := dec word hword l earliest weight (η / 2) (by positivity)
  let c' : ℝ := max 0 (Real.log (2 * M₂ / η))
  let X : ℝ := (|weight| + c') / p + 1
  let H₂ := logScaleThreshold m (O.family.bufferBound + 1) X
  let H₃ := Hilbert16.ExponentialMonomial.scaleModulusThreshold A
  refine ⟨⟨H₁.comparisons ++ (H₂.comparisons ++ H₃.comparisons)⟩, L₁,
    cH₁.append ((logScaleThreshold_commonFar A _ X).append
      (Hilbert16.ExponentialMonomial.scaleModulusThreshold_commonFar A)), ?_⟩
  have upper : ∀ i sign (j : Fin m), j ≤ F.freeNode l → ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      0 ≤ signedHeight sign z →
      ForwardTarget A ⟨far₁.comparisons ++ (far₂.comparisons ++ far₀.comparisons)⟩ i z →
      AngularAccuracyLead.value fixed L₁ ≤ familyLead A i z →
      (⟨H₁.comparisons ++ (H₂.comparisons ++ H₃.comparisons)⟩ : RateThreshold m).Ready (A.test i).path z.re →
      Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) *
        ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ η := by
    intro i sign j hj z usable h0 target hL ready
    have r₁ : H₁.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
    have r₂ : H₂.Ready (A.test i).path z.re :=
      fun e he => ready e (List.mem_append_right _ (List.mem_append_left _ he))
    have r₃ : H₃.Ready (A.test i).path z.re :=
      fun e he => ready e (List.mem_append_right _ (List.mem_append_right _ he))
    by_cases hf : z ∈ ((O.family.test i).geometry.room sign j).fringe
    · have hgap := gap word hword i sign j z hf target.right.left (past L₁ i z (max_le (sub_nonneg.mpr target.1) hL))
      set E := Real.exp (weight * (O.family.test i).path.referenceLog (F.freeNode l) z.re) with hE
      have E_nonneg : 0 ≤ E := Real.exp_nonneg _
      have nextSmall : E * ‖nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤
          η / 2 := by
        rcases lt_or_eq_of_le hj with hlt | heq
        · have hlt' : j.val < (F.freeNode l).val := hlt
          have h : j.val + 1 < m := by have := (F.freeNode l).isLt; omega
          rw [nextZeroPrefixJet, dite_eq_left_of_eq_true (eq_true h)]
          obtain ⟨u, out⟩ := fringe_next_inside (O.family.test i) h hf
          exact small₁ i sign ⟨j.val + 1, h⟩ (Fin.le_def.mpr (by simp only; omega)) z u out
            (Hilbert16.PackageProofs.TerminalIsolation.signedHeight_positive_of_nonroot _ (Nat.succ_pos j.val) u.1).le target.left hL r₁
        · obtain ⟨imaginary, mem⟩ := earliest.1
          have zero : nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z = 0 := by
            by_cases h : j.val + 1 < m
            · rw [nextZeroPrefixJet, dite_eq_left_of_eq_true (eq_true h)]
              refine raw_jet_eq_zero_of_later (O.evaluation i) sign _ l ?_ word ⟨imaginary, mem⟩
                (next₀ i sign j z hf target.right.right h)
              show (F.freeNode l).val < j.val + 1
              rw [← heq]
              omega
            · rw [nextZeroPrefixJet, dite_eq_right_of_eq_false (eq_false h),
                ordinaryCoefficientExtension_jet_eq_zero_of_free _ word ⟨_, mem, by simp⟩]
              rfl
          rw [zero, norm_zero, mul_zero]
          positivity
      have gapSmall : E * (M₂ * Real.exp (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)) ≤
          η / 2 := by
        have order0 := Hilbert16.ExponentialMonomial.scaleModulusThreshold_gap A i r₃ hj
        rw [← O.referenceLog_eq i] at order0
        obtain ⟨hX, hsq⟩ := scale_ge_sq_of_logScaleThreshold (O.family.test i) (O.family.buffer_bound i) X sign j hf.1
          ((O.ready_iff i H₂ z.re).mpr r₂)
        have flpos0 := (O.family.test i).geometry.reference_positive sign j (F.freeNode l) z.re hf.1.1
        have fj10 := (O.family.test i).geometry.reference_positive sign j j z.re hf.1.1
        set fl := (O.family.test i).path.referenceLog (F.freeNode l) z.re with hfl
        set fj := (O.family.test i).path.referenceLog j z.re with hfj
        set S := (((O.family.test i).geometry.determination sign j).scale j z).re with hS
        have order : fl ≤ fj := order0
        have flpos : 0 ≤ fl := by linarith
        have fj1 : 1 ≤ fj := by linarith
        have c'nonneg : 0 ≤ c' := le_max_left _ _
        have weightBound : weight * fl ≤ |weight| * fj := by
          calc weight * fl ≤ |weight| * fl := mul_le_mul_of_nonneg_right (le_abs_self _) flpos
            _ ≤ |weight| * fj := mul_le_mul_of_nonneg_left order (abs_nonneg _)
        have scaleBound : |weight| * fj + c' ≤ p * S := by
          have hX' : (|weight| + c') / p + 1 ≤ fj := hX
          have step : (|weight| + c') + p ≤ p * fj := by
            have := mul_le_mul_of_nonneg_left hX' ppos.le
            rw [mul_add, mul_div_cancel₀ _ ppos.ne', mul_one] at this
            exact this
          nlinarith [mul_le_mul_of_nonneg_left hsq ppos.le]
        have logBound : Real.log (2 * M₂ / η) ≤ c' := le_max_right _ _
        have exponent : weight * fl + -p * S ≤ -Real.log (2 * M₂ / η) := by linarith
        have hEdef : E = Real.exp (weight * fl) := hE
        calc E * (M₂ * Real.exp (-p * S)) = M₂ * Real.exp (weight * fl + -p * S) := by
              rw [hEdef, Real.exp_add]
              ring
          _ ≤ M₂ * Real.exp (-Real.log (2 * M₂ / η)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr exponent) M₂pos.le
          _ = η / 2 := by
              rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
              field_simp
      have split : ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤
          ‖nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ +
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
              nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ := by
        have := norm_add_le (nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z)
          (((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z)
        simpa using this
      calc E * ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖
          ≤ E * ‖nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ +
            E * (M₂ * Real.exp (-p * (((O.family.test i).geometry.determination sign j).scale j z).re)) := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (split.trans (add_le_add le_rfl hgap)) E_nonneg
        _ ≤ η / 2 + η / 2 := add_le_add nextSmall gapSmall
        _ = η := by ring
    · exact (small₁ i sign j hj z usable hf h0 target.left hL r₁).trans (by linarith)
  intro i sign j hj z usable target hL ready
  by_cases h0 : 0 ≤ signedHeight sign z
  · exact upper i sign j hj z usable h0 target hL ready
  · obtain ⟨hj0, usable', pos'⟩ := usable_other_side _ usable (lt_of_not_ge h0)
    rw [raw_jet_root_sides (O.evaluation i) sign hj0 (dom₀ i sign j z usable target.right.right)
      (dom₀ i (!sign) j z usable' target.right.right)]
    exact upper i (!sign) j hj z usable' pos'.le target hL ready

theorem zeroPrefixFreeDecay_of_insideUsing {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    {fixed : Option ℝ}
    (inside : ZeroPrefixFreeDecayInside asked O fixed) (gaps : ZeroPrefixGaps asked O)
    (presence : ZeroPrefixPresence O) : ZeroPrefixFreeDecay asked O fixed :=
  zeroPrefixFreeDecay_of_insideUsingOn O inside (gaps.on (fun _ _ => True)) (fun _ _ _ _ => trivial) presence

theorem zeroPrefixFreeDecay_of_inside {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    (inside : ZeroPrefixFreeDecayInside asked O) (gaps : ZeroPrefixGaps asked O)
    (presence : ZeroPrefixPresence O) : ZeroPrefixFreeDecay asked O :=
  zeroPrefixFreeDecay_of_insideUsing (fixed := none) O inside gaps presence


#print axioms scale_ge_sq_of_logScaleThreshold
#print axioms zeroPrefixFreeDecay_of_inside

end Hilbert16.CleanRoom
