import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryDerivativeWord
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularAccuracyLead
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveRootSides
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PackageProofs.TerminalIsolation.CentralGeometry
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.Retest.FormalArray
/-! # Ordinary jets on the usable bands from the jets inside the contours

The leading separation bounds the zero-prefix raws and gives their limits inside the chosen contours. On the owning
fringe of band `j` the gap to the next zero-prefix raw is exponentially small, and the fringe lies inside the contours
of band `j + 1`; at the last band the next raw is the exponent-zero germ. So the bounds and the limits pass from the
inside of the contours to the whole usable bands. Source: `04-calculus.tex:561–575`; `02-flags.tex:581–634`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Logarithm comparisons which make the real part of every band scale at least `X` for buffer powers at most `N`. -/
def logScaleThreshold (m N : ℕ) (X : ℝ) : RateThreshold m :=
  ⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j,
    max X (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)))⟩

theorem logScaleThreshold_commonFar {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (N : ℕ) (X : ℝ) : CommonFar A (logScaleThreshold m N X) := by
  intro e he
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
  exact Or.inl ⟨j, rfl⟩

/-- Where the logarithm comparisons are ready, the real part of the band scale is at least `X`.
Source: `02-flags.tex:602–630`. -/
theorem scale_ge_of_logScaleThreshold {R : PacketRequest m n k b} (T : PacketTest F n b R) {N : ℕ}
    (hbuf : T.geometry.bufferPower ≤ N) (X : ℝ) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hr : (logScaleThreshold m N X).Ready T.path z.re) :
    X ≤ ((T.geometry.determination sign j).scale j z).re := by
  set f := T.path.referenceLog j z.re with hf
  have href : 1 < f := T.geometry.reference_positive sign j j z.re hz.1
  have hge := hr _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  change max X (((N + 1 : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)) ≤ f at hge
  have hX : X ≤ f := (le_max_left _ _).trans hge
  have hexp : (1 + f) ^ (N + 1) ≤ T.path.scale j z.re :=
    Hilbert16.ExponentialMonomial.one_add_pow_le_exp_of_ge (N + 1) (by linarith) ((le_max_right _ _).trans hge)
  have hbase : 1 ≤ 1 + f := by linarith
  have hpow : (1 + f) ^ T.geometry.bufferPower * (1 + f) ≤ (1 + f) ^ (N + 1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hbase (by omega)
  have hden : 0 < (1 + f) ^ T.geometry.bufferPower := pow_pos (by linarith) _
  have hdiv : 1 + f ≤ T.path.scale j z.re / (1 + f) ^ T.geometry.bufferPower := by
    rw [le_div_iff₀ hden]
    nlinarith
  linarith [T.geometry.retained_buffer sign j j z le_rfl hz]

variable {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Inside the contours, on or above the real ray, the ordinary jets of the zero-prefix raws are bounded with one
constant for the family, at the lead `L`.
Source: `04-calculus.tex:561–571`; `03-separation.tex:222–262`. -/
def ZeroPrefixJetBoundsInside (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed) (L : ℝ) : Prop :=
  ∃ (M : ℝ) (far : RateThreshold m), 0 < M ∧ CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word →
      ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
      z ∉ ((O.family.test i).geometry.room sign j).fringe → 0 ≤ signedHeight sign z →
      ForwardTarget A far i z → L ≤ familyLead A i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M

/-- Inside the contours, on or above the real ray, the ordinary jets of the zero-prefix raws converge to those of the
exponent-zero germ.
Source: `04-calculus.tex:561–571`; `03-separation.tex:222–262,1409–1427`. -/
def ZeroPrefixJetLimitsInside (asked : PacketRequest m n k b) (O : FlagPacketResponse A seed)
    (fixed : Option ℝ := none) : Prop :=
  ∃ far : RateThreshold m, CommonFar A far ∧
    ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ η : ℝ, 0 < η →
      ∃ (H : RateThreshold m) (L : AngularAccuracyLead fixed), CommonFar A H ∧
        ∀ i sign (j : Fin m), ∀ z, z ∈ usablePacketBand (O.family.test i) sign j →
          z ∉ ((O.family.test i).geometry.room sign j).fringe → 0 ≤ signedHeight sign z →
          ForwardTarget A far i z → AngularAccuracyLead.value fixed L ≤ familyLead A i z → H.Ready (A.test i).path z.re →
          ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
            complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
              ((O.family.test i).input z)‖ ≤ η

/-- A point of the owning fringe of a band below the last is a point of the next usable band inside its contours. -/
theorem fringe_next_inside (T : PacketTest F n b R) {sign : Bool} {j : Fin m} (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).fringe) :
    z ∈ usablePacketBand T sign ⟨j.val + 1, h⟩ ∧ z ∉ (T.geometry.room sign ⟨j.val + 1, h⟩).fringe :=
  Hilbert16.PacketCalculus.SourceAlgebra.fringe_subset_next_belowSide T.geometry h hz

/-- The bounds of the ordinary jets on the usable bands, from the bounds inside the contours and the gaps.
Source: `04-calculus.tex:561–575`. -/
theorem zeroPrefixJetBounds_of_insideOn {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed) {L₁ : ℝ}
    (inside : ZeroPrefixJetBoundsInside asked O L₁) 
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on)
    (past : ∀ i z, max 0 L₁ ≤ familyLead A i z → on i z)
    (presence : ZeroPrefixPresence O)
    (coefficients : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ZeroPrefixJetBounds asked O L₁ := by
  classical
  obtain ⟨M₁, far₁, M₁pos, c₁, bound⟩ := inside
  obtain ⟨M₂, p, far₂, M₂pos, ppos, c₂, gap⟩ := gaps
  obtain ⟨far₀, c₀, _, dom₀, _⟩ := presence
  choose Mw hMw using fun w : List (ComplexDerivativeSlot (n + k)) =>
    Hilbert16.PacketCalculus.ordinaryCoefficient_jet_bounded (C.coefficient true 0)
      R.ordinary.larger_compact_closure coefficients w
  let Mc : ℝ := ∑ w ∈ asked.derivatives, |Mw w|
  have Mc_nonneg : 0 ≤ Mc := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have upper : ∀ word ∈ asked.derivatives, OrdinaryDerivativeWord word → ∀ i sign (j : Fin m) z,
      z ∈ usablePacketBand (O.family.test i) sign j → 0 ≤ signedHeight sign z →
      ForwardTarget A ⟨far₁.comparisons ++ far₂.comparisons⟩ i z → L₁ ≤ familyLead A i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤ M₁ + M₂ + Mc := by
    intro word hword ordinary i sign j z usable h0 target hL
    by_cases hf : z ∈ ((O.family.test i).geometry.room sign j).fringe
    · have hgap := gap word hword i sign j z hf target.right (past i z (max_le (sub_nonneg.mpr target.1) hL))
      have scale_nonneg := Hilbert16.PacketCalculus.packetTestScale_nonneg (O.family.test i) sign j z hf.1
      have small : M₂ * Real.exp (-p * (((O.family.test i).geometry.determination sign j).scale j z).re) ≤ M₂ :=
        mul_le_of_le_one_right M₂pos.le (Real.exp_le_one_iff.mpr (by nlinarith))
      have next : ‖nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤ M₁ + Mc := by
        by_cases h : j.val + 1 < m
        · rw [nextZeroPrefixJet, dite_eq_left_of_eq_true (eq_true h)]
          obtain ⟨u, out⟩ := fringe_next_inside (O.family.test i) h hf
          exact (bound word hword ordinary i sign ⟨j.val + 1, h⟩ z u out
            (Hilbert16.PackageProofs.TerminalIsolation.signedHeight_positive_of_nonroot _ (Nat.succ_pos j.val) u.1).le target.left hL).trans
            (le_add_of_nonneg_right Mc_nonneg)
        · rw [nextZeroPrefixJet, dite_eq_right_of_eq_false (eq_false h)]
          have inside : Hilbert16.ExponentialMonomial.ordinaryProjection ((O.family.test i).input z) ∈
              closure R.ordinary.larger := by
            refine subset_closure ?_
            have range := ((O.family.test i).room_ordinary_range hf.1).2
            convert range using 1
            funext l
            simp only [Hilbert16.ExponentialMonomial.ordinaryProjection_apply, PacketTest.input, Fin.append_left]
          have hb := hMw word ((O.family.test i).input z) inside
          refine (le_trans ?_ ((le_abs_self _).trans (Finset.single_le_sum (f := fun w => |Mw w|)
            (fun _ _ => abs_nonneg _) hword))).trans (le_add_of_nonneg_left M₁pos.le)
          exact hb
      calc _ ≤ ‖nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ +
            ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
              nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ := by
            have := norm_add_le (nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z)
              (((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
                nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z)
            simpa using this
        _ ≤ (M₁ + Mc) + M₂ := add_le_add next (hgap.trans small)
        _ = M₁ + M₂ + Mc := by ring
    · exact (bound word hword ordinary i sign j z usable hf h0 target.left hL).trans (by linarith)
  refine ⟨M₁ + M₂ + Mc, ⟨(far₁.comparisons ++ far₂.comparisons) ++ far₀.comparisons⟩, by positivity,
    (c₁.append c₂).append c₀, ?_⟩
  intro word hword ordinary i sign j z usable target hL
  by_cases h0 : 0 ≤ signedHeight sign z
  · exact upper word hword ordinary i sign j z usable h0 target.left hL
  · obtain ⟨hj0, usable', pos'⟩ := usable_other_side _ usable (lt_of_not_ge h0)
    rw [raw_jet_root_sides (O.evaluation i) sign hj0 (dom₀ i sign j z usable target.right)
      (dom₀ i (!sign) j z usable' target.right)]
    exact upper word hword ordinary i (!sign) j z usable' pos'.le target.left hL


theorem zeroPrefixJetBounds_of_inside {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed) {L₁ : ℝ}
    (inside : ZeroPrefixJetBoundsInside asked O L₁) (gaps : ZeroPrefixGaps asked O)
    (presence : ZeroPrefixPresence O)
    (coefficients : closure R.ordinary.larger ⊆ (C.coefficient true 0).domain) :
    ZeroPrefixJetBounds asked O L₁ :=
  zeroPrefixJetBounds_of_insideOn O inside (gaps.on (fun _ _ => True)) (fun _ _ _ => trivial) presence coefficients

/-- The limits of the ordinary jets on the usable bands, from the limits inside the contours and the gaps.
Source: `04-calculus.tex:561–575`. -/
theorem zeroPrefixJetLimits_of_insideUsingOn {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    {fixed : Option ℝ}
    (inside : ZeroPrefixJetLimitsInside asked O fixed) 
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on)
    (past : ∀ (L : AngularAccuracyLead fixed) i z, max 0 (AngularAccuracyLead.value fixed L) ≤ familyLead A i z → on i z)
    (presence : ZeroPrefixPresence O) : ZeroPrefixJetLimits asked O fixed := by
  obtain ⟨far₁, c₁, limit⟩ := inside
  obtain ⟨M₂, p, far₂, M₂pos, ppos, c₂, gap⟩ := gaps
  obtain ⟨far₀, c₀, _, dom₀, _⟩ := presence
  refine ⟨⟨(far₁.comparisons ++ far₂.comparisons) ++ far₀.comparisons⟩, (c₁.append c₂).append c₀,
    fun word hword ordinary η hη => ?_⟩
  obtain ⟨H₁, L₁, cH₁, near⟩ := limit word hword ordinary (η / 2) (by positivity)
  let X : ℝ := Real.log (2 * M₂ / η) / p
  let H₂ := logScaleThreshold m O.family.bufferBound X
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, L₁, cH₁.append (logScaleThreshold_commonFar A _ X), ?_⟩
  have upper : ∀ i sign (j : Fin m) z, z ∈ usablePacketBand (O.family.test i) sign j → 0 ≤ signedHeight sign z →
      ForwardTarget A ⟨far₁.comparisons ++ far₂.comparisons⟩ i z → AngularAccuracyLead.value fixed L₁ ≤ familyLead A i z →
      (⟨H₁.comparisons ++ H₂.comparisons⟩ : RateThreshold m).Ready (A.test i).path z.re →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
          ((O.family.test i).input z)‖ ≤ η := by
    intro i sign j z usable h0 target hL ready
    have r₁ : H₁.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_left _ he)
    have r₂ : H₂.Ready (A.test i).path z.re := fun e he => ready e (List.mem_append_right _ he)
    by_cases hf : z ∈ ((O.family.test i).geometry.room sign j).fringe
    · have hgap := gap word hword i sign j z hf target.right (past L₁ i z (max_le (sub_nonneg.mpr target.1) hL))
      have large := scale_ge_of_logScaleThreshold (O.family.test i) (O.family.buffer_bound i) X sign j hf.1
        ((O.ready_iff i H₂ z.re).mpr r₂)
      have small : M₂ * Real.exp (-p * (((O.family.test i).geometry.determination sign j).scale j z).re) ≤ η / 2 := by
        have hpX : Real.log (2 * M₂ / η) ≤ p * (((O.family.test i).geometry.determination sign j).scale j z).re := by
          have := mul_le_mul_of_nonneg_left large ppos.le
          simp only [X] at this
          rwa [mul_div_cancel₀ _ ppos.ne'] at this
        have hexp : Real.exp (-p * (((O.family.test i).geometry.determination sign j).scale j z).re) ≤ η / (2 * M₂) := by
          rw [show η / (2 * M₂) = Real.exp (-Real.log (2 * M₂ / η)) by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]]
          exact Real.exp_le_exp.mpr (by linarith)
        calc _ ≤ M₂ * (η / (2 * M₂)) := mul_le_mul_of_nonneg_left hexp M₂pos.le
          _ = η / 2 := by field_simp
      by_cases h : j.val + 1 < m
      · have next := hgap
        rw [nextZeroPrefixJet, dite_eq_left_of_eq_true (eq_true h)] at next
        obtain ⟨u, out⟩ := fringe_next_inside (O.family.test i) h hf
        have hnear := near i sign ⟨j.val + 1, h⟩ z u out
          (Hilbert16.PackageProofs.TerminalIsolation.signedHeight_positive_of_nonroot _ (Nat.succ_pos j.val) u.1).le target.left hL r₁
        calc _ ≤ ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
                ((O.evaluation i).raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).jet word z‖ +
              ‖((O.evaluation i).raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).jet word z -
                complexIndependentJet word (ordinaryCoefficientExtension (C.coefficient true 0).value)
                  ((O.family.test i).input z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ η / 2 + η / 2 := add_le_add (next.trans small) hnear
          _ = η := by ring
      · have next := hgap
        rw [nextZeroPrefixJet, dite_eq_right_of_eq_false (eq_false h)] at next
        exact (next.trans small).trans (by linarith)
    · exact (near i sign j z usable hf h0 target.left hL r₁).trans (by linarith)
  intro i sign j z usable target hL ready
  by_cases h0 : 0 ≤ signedHeight sign z
  · exact upper i sign j z usable h0 target.left hL ready
  · obtain ⟨hj0, usable', pos'⟩ := usable_other_side _ usable (lt_of_not_ge h0)
    rw [raw_jet_root_sides (O.evaluation i) sign hj0 (dom₀ i sign j z usable target.right)
      (dom₀ i (!sign) j z usable' target.right)]
    exact upper i (!sign) j z usable' pos'.le target.left hL ready

theorem zeroPrefixJetLimits_of_insideUsing {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    {fixed : Option ℝ}
    (inside : ZeroPrefixJetLimitsInside asked O fixed) (gaps : ZeroPrefixGaps asked O)
    (presence : ZeroPrefixPresence O) : ZeroPrefixJetLimits asked O fixed :=
  zeroPrefixJetLimits_of_insideUsingOn O inside (gaps.on (fun _ _ => True)) (fun _ _ _ _ => trivial) presence

theorem zeroPrefixJetLimits_of_inside {asked : PacketRequest m n k b} (O : FlagPacketResponse A seed)
    (inside : ZeroPrefixJetLimitsInside asked O) (gaps : ZeroPrefixGaps asked O)
    (presence : ZeroPrefixPresence O) : ZeroPrefixJetLimits asked O :=
  zeroPrefixJetLimits_of_insideUsing (fixed := none) O inside gaps presence


#print axioms scale_ge_of_logScaleThreshold
#print axioms zeroPrefixJetBounds_of_inside
#print axioms zeroPrefixJetLimits_of_inside

end Hilbert16.CleanRoom
