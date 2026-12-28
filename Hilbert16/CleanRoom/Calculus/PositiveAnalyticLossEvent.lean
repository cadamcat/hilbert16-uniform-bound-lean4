import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLossPoints
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputLosses
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindow
/-! # The source-loss event of the output

For every positive level the output's sources lose at most the level times their cost plus a
constant, at every threshold listing the comparisons of finitely many thresholds of the family:
those of the frame's and the members' own losses and of the frame's cross losses at the level, and
those of the members' cross losses at a level smaller by the longest completed word. The constant
dominates the constants of these events and the loss constants of the requested raws.
Source: `03-separation.tex:174–205`, `04-calculus.tex:59–70,407–452`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## Finite unions of thresholds -/

/-- The threshold listing the comparisons of finitely many thresholds. -/
def finThreshold {X : Type} [Fintype X] (T : X → RateThreshold m) : RateThreshold m :=
  ⟨Finset.univ.toList.flatMap fun x => (T x).comparisons⟩

theorem mem_finThreshold {X : Type} [Fintype X] (T : X → RateThreshold m) (x : X)
    {c : RateExpression m × ℝ} (hc : c ∈ (T x).comparisons) : c ∈ (finThreshold T).comparisons :=
  List.mem_flatMap.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), hc⟩

theorem exists_of_mem_finThreshold {X : Type} [Fintype X] {T : X → RateThreshold m}
    {c : RateExpression m × ℝ} (hc : c ∈ (finThreshold T).comparisons) :
    ∃ x, c ∈ (T x).comparisons := by
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hc
  exact ⟨x, hx⟩

/-- Finitely many family events hold together, each above its own constant and threshold. -/
theorem eventually_choose {O : PacketRequest m n k b} {ι : Type}
    {fam : ControlledPacketTests F b O ι} {X : Type} {P : X → ℝ → RateThreshold m → Prop}
    (hP : ∀ x, EventuallyInFamilyThreshold fam (P x)) :
    ∃ (K₀ : X → ℝ) (H₀ : X → RateThreshold m),
      (∀ x, ∀ c ∈ (H₀ x).comparisons, ∃ t ∈ fam.threshold.comparisons, c.1 = t.1) ∧
      ∀ x K H, K₀ x ≤ K → (∀ c ∈ (H₀ x).comparisons, c ∈ H.comparisons) → P x K H :=
  ⟨fun x => Classical.choose (hP x), fun x => Classical.choose (Classical.choose_spec (hP x)),
    fun x => (Classical.choose_spec (Classical.choose_spec (hP x))).1,
    fun x => (Classical.choose_spec (Classical.choose_spec (hP x))).2⟩

theorem le_sum_abs {X : Type} [Fintype X] (f : X → ℝ) (x : X) : f x ≤ ∑ y, |f y| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun y => |f y|) (fun y _ => abs_nonneg _)
    (Finset.mem_univ x))

theorem sum_abs_nonneg {X : Type} [Fintype X] (f : X → ℝ) : 0 ≤ ∑ y, |f y| :=
  Finset.sum_nonneg fun y _ => abs_nonneg _

/-! ## The event -/

section Event

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  (hsrc : (sourceRequest A R).Refines O)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em) (cB : ℝ)
  {Hw : RateThreshold m} (W : ZeroPrefixWindow H fam Em Hw (R.derivatives.sup List.length))
  (hwords : ∀ w : List (ComplexDerivativeSlot (n + k)),
    w.length ≤ R.derivatives.sup List.length → w ∈ O.derivatives)
  (hlift : ∀ i e sign j, (Em i e).lift sign j = (E i).lift sign j)
  (hterm : ∀ i e sign, (Em i e).terminalLift sign = (E i).terminalLift sign)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

set_option maxHeartbeats 800000 in
include hsrc W hwords hlift hterm in
/-- **The source-loss event of the output.** For bounds of the output whose sources come from the
members' and the frame's sources and whose threshold readies the window, the output's sources
have numerical loss tails at every positive level. -/
theorem output_lossEvent (U : UniformPacketBounds (fam.weaken h htay) Out)
    (hU : ∀ s : PacketSourceIndex U, OutputSourceOf H rm h htay fam E Em window ready covers J
      J.context cB (outputReserve J) s.member s.sign s.band s.atom s.term)
    (hUW : ∀ i u, U.threshold.Ready (fam.test i).path u → Hw.Ready (fam.test i).path u) :
    FixedSourceLossEvent (fam.weaken h htay) Out U
      (outputLossData H rm h hB htay fam E Em window ready covers J cB U hU) := by
  classical
  have hcoef : ∀ x : Bool × PacketLabel m, ∃ K : ℝ, 0 ≤ K ∧ RawCoeffBound H W.center W.radius
      W.jetBound x.1 x.2.1 x.2.2 (R.derivatives.sup List.length) K := fun x =>
    exists_rawCoeffBound H W.ball x.1 x.2.1 x.2.2 (R.derivatives.sup List.length)
      (zero_le_one.trans W.jetBound_one)
  choose Kco hKco0 hKco using hcoef
  intro ε hε
  have hN : (0 : ℝ) < wordBound A R + 1 := by positivity
  obtain ⟨ε₁, hε₁, habs⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ (wordBound A R : ℝ) * ε₁ ≤ ε :=
    ⟨ε / (wordBound A R + 1), div_pos hε hN, by
      rw [← mul_div_assoc, div_le_iff₀ hN]
      nlinarith⟩
  obtain ⟨Ka, Ha, hHa, hPa⟩ := eventually_choose
    (fun e : Fin s => (J.member e).sourceLossEvent ε hε)
  obtain ⟨Kb, Hb, hHb, hPb⟩ := J.context.sourceLossEvent ε hε
  obtain ⟨Kc, Hc, hHc, hPc⟩ := eventually_choose (fun e : Fin s => J.cross_context_member e ε hε)
  obtain ⟨Kd, Hd, hHd, hPd⟩ := eventually_choose
    (fun p : Fin s × Fin s => J.cross_member_member p.1 p.2 ε₁ hε₁)
  obtain ⟨Ke, He, hHe, hPe⟩ := eventually_choose (fun e : Fin s => J.cross_member_context e ε₁ hε₁)
  let T : Fin s ⊕ Fin s ⊕ (Fin s × Fin s) ⊕ Fin s ⊕ Fin s ⊕ Unit ⊕ Unit → RateThreshold m :=
    Sum.elim Ha (Sum.elim Hc (Sum.elim Hd (Sum.elim He (Sum.elim (fun e => (J.member e).threshold)
      (Sum.elim (fun _ => Hb) (fun _ => J.context.threshold))))))
  let K₁ : ℝ := (∑ p, |Kd p|) + ∑ e, |Ke e|
  have hK₁ : 0 ≤ K₁ := add_nonneg (sum_abs_nonneg Kd) (sum_abs_nonneg Ke)
  let Kp : ℝ := ∑ x ∈ requestedPairs R,
    rawLossConstant A (R.derivatives.sup List.length) (Kco x) K₁ x.1 x.2.1 x.2.2
  have hKp : 0 ≤ Kp := Finset.sum_nonneg fun x _ =>
    rawLossConstant_nonneg A _ (Kco x) hK₁ x.1 x.2.1 x.2.2
  refine ⟨(∑ e, |Ka e|) + |Kb| + (∑ e, |Kc e|) + Kp, finThreshold T, ?_, ?_⟩
  · intro c hc
    obtain ⟨x, hx⟩ := exists_of_mem_finThreshold hc
    rcases x with e | e | p | e | e | u | u
    · exact hHa e c hx
    · exact hHc e c hx
    · exact hHd p c hx
    · exact hHe e c hx
    · exact (J.member e).threshold_expressions c hx
    · exact hHb c hx
    · exact J.context.threshold_expressions c hx
  · intro K Hth hK hH
    have hmem : ∀ x, ∀ c ∈ (T x).comparisons, c ∈ Hth.comparisons := fun x c hc =>
      hH c (mem_finThreshold T x hc)
    have hA := sum_abs_nonneg Ka
    have hC := sum_abs_nonneg Kc
    have hb0 := abs_nonneg Kb
    have hKa : ∀ e, Ka e ≤ K := fun e => by linarith [le_sum_abs Ka e]
    have hKb : Kb ≤ K := by linarith [le_abs_self Kb]
    have hKc : ∀ e, Kc e ≤ K := fun e => by linarith [le_sum_abs Kc e]
    have hKd : ∀ p, Kd p ≤ K₁ := fun p =>
      (le_sum_abs Kd p).trans (le_add_of_nonneg_right (sum_abs_nonneg Ke))
    have hKe : ∀ e, Ke e ≤ K₁ := fun e =>
      (le_sum_abs Ke e).trans (le_add_of_nonneg_left (sum_abs_nonneg Kd))
    have hKp' : Kp ≤ K := by linarith
    have hthM : ∀ e, ∀ c ∈ (J.member e).threshold.comparisons, c ∈ Hth.comparisons :=
      fun e => hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl e)))))
    have hthC : ∀ c ∈ J.context.threshold.comparisons, c ∈ Hth.comparisons :=
      hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))
    refine ⟨by linarith, fun _ => ?_⟩
    exact output_lossBounds H rm h hB htay hsrc fam E Em window ready covers J cB W hwords hlift
      hterm U hU hUW hε₁.le hK₁
      (fun e => (hPa e K Hth (hKa e) (hmem (Sum.inl e))).2 (hthM e))
      ((hPb K Hth hKb (hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))).2
        hthC)
      (fun e t => (hPc e K Hth (hKc e) (hmem (Sum.inr (Sum.inl e)))).2 hthC (hthM e) t)
      (fun e e' t => (hPd (e', e) K₁ Hth (hKd (e', e))
        (hmem (Sum.inr (Sum.inr (Sum.inl (e', e)))))).2 (hthM e') (hthM e) t)
      (fun e' t => (hPe e' K₁ Hth (hKe e') (hmem (Sum.inr (Sum.inr (Sum.inr (Sum.inl e')))))).2
        (hthM e') hthC t)
      habs hKco0 hKco le_rfl
      (fun x hx => (Finset.single_le_sum (f := fun x : Bool × PacketLabel m =>
        rawLossConstant A (R.derivatives.sup List.length) (Kco x) K₁ x.1 x.2.1 x.2.2)
        (fun y _ => rawLossConstant_nonneg A _ (Kco y) hK₁ y.1 y.2.1 y.2.2) hx).trans hKp')

end Event

#print axioms finThreshold
#print axioms eventually_choose
#print axioms output_lossEvent

end Hilbert16.CleanRoom.PositiveAnalytic
