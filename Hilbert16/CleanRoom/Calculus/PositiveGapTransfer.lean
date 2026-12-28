import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.NextZeroPrefixJet
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveInsideFree
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # From the zero-prefix raw of the band before to that of the band, by the gap

On the fringe of a band `b` before the last, the gap of the response bounds the word jets of the zero-prefix raw of `b`
minus those of the zero-prefix raw of the next band `b + 1` by `M exp (-p Re Z_b)`; the real part of the scale is
positive on the room. So at the points of the fringe of `b` the word jets of the zero-prefix raw of `b + 1` are at most
those of `b` plus `M`, and bounds along sequences of such target points pass from the band `b` to the band `b + 1`.
Far out the scale of `b` is at least `exp f / (1 + f) ^ N` with `f` the logarithm of `b`, which beats `exp (w g)` for
the logarithm `g ≤ f` of a later node; so the decay weighted by a later node passes too.
Source: `04-calculus.tex:95–109,494–537,569–575` (the gap transitions); `03-separation.tex:1128–1147,1335–1354`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The next zero-prefix jet of a band before the last is the word jet of the zero-prefix raw of the next band. -/
theorem nextZeroPrefixJet_of_lt {R' : PacketRequest m n k b} {T : PacketTest F n b R'} (E : PacketEvaluation C T)
    (limit : ComplexSpace n → ℂ) (sign : Bool) (bnd j : Fin m) (hj : bnd.val + 1 = j.val)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    nextZeroPrefixJet E limit sign bnd word z = (E.raw sign ⟨j.castSucc, 0⟩).jet word z := by
  have h : bnd.val + 1 < m := hj ▸ j.isLt
  unfold nextZeroPrefixJet
  rw [dif_pos h]
  have hfin : (⟨bnd.val + 1, h⟩ : Fin m) = j := Fin.ext hj
  rw [hfin]

/-- At a target point of the fringe of a band `bnd` before the band `j = bnd + 1`, with the gap of the response, the
word jets of the zero-prefix raw of `j` are at most those of `bnd` plus the constant of the gap. -/
theorem norm_next_jet_le_of_gapOn {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed} {M p : ℝ}
    {far : RateThreshold m} (hp : 0 < p) (hM : 0 < M)
    {on : ι → ℂ → Prop}
    (gap : ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z → on i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re))
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives) {i : ι} {sign : Bool}
    {bnd j : Fin m} (hj : bnd.val + 1 = j.val) {z : ℂ}
    (fringe : z ∈ ((O.family.test i).geometry.room sign bnd).fringe)
    (target : ForwardTarget A far i z) (inside : on i z) :
    ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤
      ‖((O.evaluation i).raw sign ⟨bnd.castSucc, 0⟩).jet word z‖ + M := by
  have h := gap word hword i sign bnd z fringe target inside
  rw [nextZeroPrefixJet_of_lt _ _ sign bnd j hj] at h
  have hpos : 0 < (((O.family.test i).geometry.determination sign bnd).scale bnd z).re :=
    (O.family.test i).geometry.scale_re_positive le_rfl fringe.1
  have hexp : Real.exp (-p * (((O.family.test i).geometry.determination sign bnd).scale bnd z).re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hMexp : M * Real.exp (-p * (((O.family.test i).geometry.determination sign bnd).scale bnd z).re) ≤ M := by
    have := mul_le_mul_of_nonneg_left hexp hM.le
    linarith
  set X := ((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z
  set Y := ((O.evaluation i).raw sign ⟨bnd.castSucc, 0⟩).jet word z
  calc ‖X‖ = ‖Y - (Y - X)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖Y‖ + ‖Y - X‖ := norm_sub_le _ _
    _ ≤ ‖Y‖ + M := by linarith [h, hMexp]


theorem norm_next_jet_le_of_gap {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed} {M p : ℝ}
    {far : RateThreshold m} (hp : 0 < p) (hM : 0 < M)
    (gap : ∀ word ∈ asked.derivatives, ∀ i sign (j : Fin m), ∀ z,
      z ∈ ((O.family.test i).geometry.room sign j).fringe →
      ForwardTarget A far i z →
      ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z -
        nextZeroPrefixJet (O.evaluation i) (C.coefficient true 0).value sign j word z‖ ≤ M * Real.exp
          (-p * (((O.family.test i).geometry.determination sign j).scale j z).re))
    {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives) {i : ι} {sign : Bool}
    {bnd j : Fin m} (hj : bnd.val + 1 = j.val) {z : ℂ}
    (fringe : z ∈ ((O.family.test i).geometry.room sign bnd).fringe)
    (target : ForwardTarget A far i z) :
    ‖((O.evaluation i).raw sign ⟨j.castSucc, 0⟩).jet word z‖ ≤
      ‖((O.evaluation i).raw sign ⟨bnd.castSucc, 0⟩).jet word z‖ + M :=
  norm_next_jet_le_of_gapOn hp hM (on := fun _ _ => True)
    (fun w hw i sign j z fringe target _ => gap w hw i sign j z fringe target) hword hj fringe target trivial

/-- Along target points of the fringe of a band `bnd` before the band `j = bnd + 1`, eventually bounded word jets of the
zero-prefix raw of `bnd` give eventually bounded word jets of the zero-prefix raw of `j`, by the gap of the
response. -/
theorem bounded_next_of_gapOn {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val) (i : ℕ → ι) (z : ℕ → ℂ)
    (fringe : ∀ᶠ q in atTop, z q ∈ ((O.family.test (i q)).geometry.room sign bnd).fringe)
    (inside : ∀ q, on (i q) (z q))
    (target : ∀ far : RateThreshold m, CommonFar A far →
      ∀ᶠ q in atTop, ForwardTarget A far (i q) (z q))
    (bounded : ∃ B : ℝ, ∀ᶠ q in atTop, ‖((O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)‖ ≤ B) :
    ∃ B : ℝ, ∀ᶠ q in atTop, ‖((O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)‖ ≤ B := by
  obtain ⟨M, p, far, hM, hp, common, gap⟩ := gaps
  obtain ⟨B, hB⟩ := bounded
  refine ⟨B + M, ?_⟩
  filter_upwards [fringe, target far common, hB] with q hfr htg hb
  have := norm_next_jet_le_of_gapOn hp hM gap hword hj hfr htg (inside q)
  linarith


theorem bounded_next_of_gap {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    (gaps : ZeroPrefixGaps asked O) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val) (i : ℕ → ι) (z : ℕ → ℂ)
    (fringe : ∀ᶠ q in atTop, z q ∈ ((O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ far : RateThreshold m, CommonFar A far →
      ∀ᶠ q in atTop, ForwardTarget A far (i q) (z q))
    (bounded : ∃ B : ℝ, ∀ᶠ q in atTop, ‖((O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)‖ ≤ B) :
    ∃ B : ℝ, ∀ᶠ q in atTop, ‖((O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)‖ ≤ B :=
  bounded_next_of_gapOn (gaps.on (fun _ _ => True)) hword hj i z fringe (fun _ => trivial) target bounded

/-- Along target points of the fringe of a band `bnd` before the band `j = bnd + 1`, ready at the levels `q`, the decay
of the word jets of the zero-prefix raw of `bnd` weighted by `exp (w f_l)` at a node `l` from `j` on gives the same
decay for the zero-prefix raw of `j`, by the gap of the response. -/
theorem freeDecay_next_of_gapOn {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    {on : ι → ℂ → Prop} (gaps : ZeroPrefixGapsOn asked O on) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val) {node : Fin m} (hnode : j ≤ node) (weight : ℝ)
    (i : ℕ → ι) (z : ℕ → ℂ)
    (fringe : ∀ q, z q ∈ ((O.family.test (i q)).geometry.room sign bnd).fringe)
    (inside : ∀ q, on (i q) (z q))
    (target : ∀ far : RateThreshold m, CommonFar A far →
      ∀ᶠ q in atTop, ForwardTarget A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (decay : ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (O.family.test (i q)).path.referenceLog node (z q).re) *
        ‖((O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)‖ ≤ η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (O.family.test (i q)).path.referenceLog node (z q).re) *
        ‖((O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)‖ ≤ η := by
  obtain ⟨M, p, far, hM, hp, common, gap⟩ := gaps
  intro η hη
  obtain ⟨F₀, absorb⟩ := exists_log_absorb O.family.bufferBound M weight hp (half_pos hη)
  have hbnd : bnd < node := lt_of_lt_of_le (Fin.lt_def.mpr (by omega)) hnode
  filter_upwards [decay (η / 2) (half_pos hη), target far common,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop F₀] with q hdec htg hq
  set Ot := O.family.test (i q)
  set u := (z q).re
  have hpath : (A.test (i q)).path.referenceLog = Ot.path.referenceLog := (O.same_inputs (i q)).2.1
  have readyq := ready q
  have logb : (q : ℝ) ≤ Ot.path.referenceLog bnd u := by
    have := rateGapLevelThreshold_log_ge readyq bnd
    rwa [hpath] at this
  have logl : (q : ℝ) ≤ Ot.path.referenceLog node u := by
    have := rateGapLevelThreshold_log_ge readyq node
    rwa [hpath] at this
  have hgf : Ot.path.referenceLog node u ≤ Ot.path.referenceLog bnd u := by
    have := rateGapLevelThreshold_gap_ge readyq hbnd
    rw [hpath] at this
    have hnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg _
    linarith
  have hg0 : 0 ≤ Ot.path.referenceLog node u := le_trans (Nat.cast_nonneg _) logl
  have room : z q ∈ (Ot.geometry.room sign bnd).domain := (fringe q).1
  have buffer := Ot.geometry.retained_buffer sign bnd bnd (z q) le_rfl room
  have hscale : Ot.path.scale bnd u = Real.exp (Ot.path.referenceLog bnd u) := rfl
  set f := Ot.path.referenceLog bnd u
  have hf1 : 0 ≤ f := le_trans (Nat.cast_nonneg _) logb
  have hbase : 1 ≤ 1 + f := by linarith
  have hpowle : (1 + f) ^ Ot.geometry.bufferPower ≤ (1 + f) ^ O.family.bufferBound :=
    pow_le_pow_right₀ hbase (O.family.buffer_bound _)
  have hS : Real.exp f / (1 + f) ^ O.family.bufferBound ≤
      ((Ot.geometry.determination sign bnd).scale bnd (z q)).re := by
    refine le_trans ?_ buffer
    rw [hscale]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (pow_pos (by linarith) _) hpowle
  have hgap := gap word hword (i q) sign bnd (z q) (fringe q) htg (inside q)
  rw [nextZeroPrefixJet_of_lt _ _ sign bnd j hj] at hgap
  set X := ((O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)
  set Y := ((O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)
  set E := Real.exp (weight * Ot.path.referenceLog node u)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hXY : ‖X‖ ≤ ‖Y‖ + ‖Y - X‖ := by
    calc ‖X‖ = ‖Y - (Y - X)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖Y‖ + ‖Y - X‖ := norm_sub_le _ _
  have hab := absorb f _ _ (hq.trans logb) hgf hg0 hS
  calc E * ‖X‖ ≤ E * (‖Y‖ + ‖Y - X‖) := mul_le_mul_of_nonneg_left hXY hE
    _ = E * ‖Y‖ + E * ‖Y - X‖ := by ring
    _ ≤ η / 2 + E * (M * Real.exp (-p * ((Ot.geometry.determination sign bnd).scale bnd (z q)).re)) :=
        add_le_add hdec (mul_le_mul_of_nonneg_left hgap hE)
    _ ≤ η / 2 + η / 2 := by linarith [hab]
    _ = η := by ring


theorem freeDecay_next_of_gap {asked : PacketRequest m n k b} {O : FlagPacketResponse A seed}
    (gaps : ZeroPrefixGaps asked O) {word : List (ComplexDerivativeSlot (n + k))} (hword : word ∈ asked.derivatives)
    {sign : Bool} {bnd j : Fin m} (hj : bnd.val + 1 = j.val) {node : Fin m} (hnode : j ≤ node) (weight : ℝ)
    (i : ℕ → ι) (z : ℕ → ℂ)
    (fringe : ∀ q, z q ∈ ((O.family.test (i q)).geometry.room sign bnd).fringe)
    (target : ∀ far : RateThreshold m, CommonFar A far →
      ∀ᶠ q in atTop, ForwardTarget A far (i q) (z q))
    (ready : ∀ q : ℕ, (rateGapLevelThreshold m q).Ready (A.test (i q)).path (z q).re)
    (decay : ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (O.family.test (i q)).path.referenceLog node (z q).re) *
        ‖((O.evaluation (i q)).raw sign ⟨bnd.castSucc, 0⟩).jet word (z q)‖ ≤ η) :
    ∀ η : ℝ, 0 < η → ∀ᶠ q in atTop,
      Real.exp (weight * (O.family.test (i q)).path.referenceLog node (z q).re) *
        ‖((O.evaluation (i q)).raw sign ⟨j.castSucc, 0⟩).jet word (z q)‖ ≤ η :=
  freeDecay_next_of_gapOn (gaps.on (fun _ _ => True)) hword hj hnode weight i z fringe (fun _ => trivial) target ready decay

#print axioms nextZeroPrefixJet_of_lt
#print axioms norm_next_jet_le_of_gap
#print axioms bounded_next_of_gap
#print axioms freeDecay_next_of_gap

end Hilbert16.CleanRoom
