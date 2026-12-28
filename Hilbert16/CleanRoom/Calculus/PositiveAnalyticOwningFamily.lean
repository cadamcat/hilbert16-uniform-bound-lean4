import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedOwningIndex
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorExpansion
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteTaylorFibers
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.OwningExponentWords
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.PolynomialSubstitutionJets
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RemainderComposition
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ZeroCompletedTree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.FormalTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticJetBounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningAt
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningBounds
import Hilbert16.CleanRoom.IndependentRemainder
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.PrefixSupport
/-! # The owning transitions of the analytic output on a controlled family

On a controlled family, the output's transition at a zero prefix has one finite truncation, the
source truncation of the output tree, and one differentiated estimate at the requested budget.
The Taylor depth and the fraction of the child exponents that the members' children may lose
are chosen from the closed ball of the operation, the increment rate, the budget and the order
of the request, before the members' child growth is used.
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations Hilbert16.AnalyticOperations.ArgumentTaylor
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-- On a controlled family the current scale is as large as required beyond one finite
numerical threshold on the family's own reference logarithms. -/
theorem exists_scale_threshold {O : PacketRequest m n k b} {ι : Type}
    (fam : ControlledPacketTests F b O ι) (T₀ : ℝ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
      ∀ q sign j z, z ∈ ((fam.test q).geometry.room sign j).domain →
        H.Ready (fam.test q).path z.re →
          T₀ ≤ (((fam.test q).geometry.determination sign j).scale j z).re := by
  let N := fam.bufferBound + 1
  let L₀ : ℝ := max T₀ ((N : ℝ) + (N : ℝ) * (N : ℝ) * ((N : ℝ) + 1))
  refine ⟨⟨List.ofFn fun j : Fin m => (RateExpression.logarithm j, L₀)⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_ofFn.mp he with ⟨j, rfl⟩
    obtain ⟨t, ht, hteq⟩ := fam.logarithm_comparisons j
    exact ⟨t, ht, hteq.symm⟩
  · intro q sign j z hz hr
    have hge : L₀ ≤ (fam.test q).path.referenceLog j z.re := hr _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have href : 1 < (fam.test q).path.referenceLog j z.re :=
      (fam.test q).geometry.reference_positive sign j j z.re hz.1
    set x := (fam.test q).path.referenceLog j z.re with hx
    have hb : (fam.test q).geometry.bufferPower ≤ fam.bufferBound := fam.buffer_bound q
    have hexp : (1 + x) ^ N ≤ (fam.test q).path.scale j z.re :=
      one_add_pow_le_exp_of_ge N (by linarith) ((le_max_right _ _).trans hge)
    have hNdef : N = fam.bufferBound + 1 := rfl
    have hpow : (1 + x) * (1 + x) ^ (fam.test q).geometry.bufferPower ≤ (1 + x) ^ N := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith) (by rw [hNdef]; omega)
    have hden : 0 < (1 + x) ^ (fam.test q).geometry.bufferPower := by positivity
    have hratio : 1 + x ≤ (fam.test q).path.scale j z.re /
        (1 + x) ^ (fam.test q).geometry.bufferPower := by
      rw [le_div_iff₀ hden]
      linarith
    have hbuf := (fam.test q).geometry.retained_buffer sign j j z le_rfl hz
    calc T₀ ≤ L₀ := le_max_left _ _
      _ ≤ x := hge
      _ ≤ 1 + x := by linarith
      _ ≤ _ := hratio.trans hbuf

/-- A finite set of positive retained children has a positive gap. -/
theorem exists_children_gap {sign : Bool} {j : Fin m} {Mb : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb) :
    ∃ cg : ℝ, 0 < cg ∧ ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → cg ≤ v := by
  classical
  let P := Finset.univ.biUnion fun i => (trunc i).terms.filter (0 < ·)
  by_cases hP : P.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := P.exists_min_image id hP
    obtain ⟨i₀, -, hi₀⟩ := Finset.mem_biUnion.mp hv₀
    exact ⟨v₀, (Finset.mem_filter.mp hi₀).2,
      fun i v hv => hmin v (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)⟩
  · exact ⟨1, one_pos, fun i v hv =>
      (hP ⟨v, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩⟩).elim⟩

/-- A positive lower bound of the positive retained child exponents of the members. -/
def childrenGap {sign : Bool} {j : Fin m} {Mb : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb) : ℝ :=
  Classical.choose (exists_children_gap trunc)

theorem childrenGap_spec {sign : Bool} {j : Fin m} {Mb : ℝ}
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb) :
    0 < childrenGap trunc ∧ ∀ i v, v ∈ (trunc i).terms.filter (0 < ·) → childrenGap trunc ≤ v :=
  Classical.choose_spec (exists_children_gap trunc)

/-- The Taylor depth of an owning transition: a depth of the independent remainder of the
operation on a closed ball inside its domain, at half the increment rate, beyond the cutoff of the
output over the gap of the children, for the budget and the order of the request. -/
def owningRemainderDepth (H : RegularOperation A B) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) {gap : ℝ} (hgap : 0 < gap) (M : ℝ) (r : ℕ) (cg : ℝ) : ℕ :=
  Classical.choose (Calculation.independent_remainder ⌈(max 0 M + 1) / cg⌉₊
    H.domain_open H.analytic ball (half_pos hgap) zero_le_one M r (n + k))

open Classical in
/-- **The loss rate of an owning transition**: the fraction of their exponents which the members'
weighted children may lose. It is fixed by the operation, a closed ball inside its domain, the
budget, the order of the request, the gap of the children and the increment rate, before any
family. -/
def owningLossRate (H : RegularOperation A B) (y₀ : ComplexSpace s) (ρ : ℝ) (M : ℝ) (r : ℕ)
    (cg gap : ℝ) : ℝ :=
  if h : 0 < gap ∧ closedBall y₀ ρ ⊆ H.domain then
    1 / ((owningRemainderDepth H h.2 h.1 M r cg : ℝ) + 1)
  else 1

theorem owningLossRate_eq (H : RegularOperation A B) {y₀ : ComplexSpace s} {ρ : ℝ}
    (ball : closedBall y₀ ρ ⊆ H.domain) {gap : ℝ} (hgap : 0 < gap) (M : ℝ) (r : ℕ) (cg : ℝ) :
    owningLossRate H y₀ ρ M r cg gap = 1 / ((owningRemainderDepth H ball hgap M r cg : ℝ) + 1) := by
  unfold owningLossRate
  exact dif_pos ⟨hgap, ball⟩

theorem owningLossRate_pos (H : RegularOperation A B) (y₀ : ComplexSpace s) (ρ : ℝ) (M : ℝ)
    (r : ℕ) (cg gap : ℝ) : 0 < owningLossRate H y₀ ρ M r cg gap := by
  unfold owningLossRate
  split_ifs <;> positivity

/-- Every total exponent of a colored word of retained positive member children is a child
of the output tree at the zero prefix. -/
theorem finiteTaylorExponent_mem_children (H : RegularOperation A B) (sign : Bool)
    (j : Fin m) {Mb : ℝ} (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb) (N : ℕ)
    (u : FiniteTaylorIndex (fun i => (trunc i).terms.filter (0 < ·)) N) :
    finiteTaylorExponent u ∈ (Hilbert16.AnalyticOperations.OrdinaryData.completedAnalyticPacketTree H).children sign j 0 := by
  apply Or.inr
  change exponentOfCoordinates (j.val + 1) (Fin.snoc 0 (finiteTaylorExponent u)) ∈
    AddSubmonoid.closure (completedPositivePrefixSupport A sign ⟨j.val + 1, by omega⟩)
  rw [← owningExponent_eq, exponent_eq, map_sum]
  apply AddSubmonoid.sum_mem
  intro q _
  have hmem := Finset.mem_filter.mp (u.2.2 q).property
  have hchild := (((trunc (u.2.1 q)).exact_terms _).mp hmem.1).1
  have h := positive_child_completed_reachable (A := A) (sign := sign) (j := j) (u.2.1 q) _
    hmem.2 hchild
  exact AddSubmonoid.subset_closure ⟨h.1, u.2.1 q, h.2⟩

/-- **The owning transitions of the analytic output on a family.** Let the members cover their
zero prefix, their next zero prefix and their retained children on the admitted owning fringe,
at the frame's determinations, and let the output cover its parent and the retained children
of its source truncation there. Suppose that on the admitted fringe the next zero-prefix jets
and the jets of the increments are bounded, the next zero-prefix tuple lies in the inner half
of a closed ball inside the operation's domain, the increment is exponentially small, and the
members' transition remainders at the deeper budget `Mb` are bounded. Then, once the members'
weighted children lose at most the loss rate `owningLossRate` of their exponents, a rate fixed
before the family, the output has a uniform transition at the zero prefix with the requested
budget, cut at the source truncation of the output tree.
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,623–652`. -/
theorem owning_uniformTransition (H : RegularOperation A B) (rm : Room A H.domain)
    {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι)
    (Eout : ∀ q, PacketEvaluation (core H rm) (fam.test q))
    (Emem : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
    (sign : Bool) (j : Fin m) (M : ℝ) (Hth : RateThreshold m)
    (hHth : ∀ e ∈ Hth.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1)
    {Mb : ℝ} (hMb : max 0 M + 1 ≤ Mb)
    (trunc : ∀ i, PrefixTruncation (A.core i).tree sign j 0 Mb)
    {y₀ : ComplexSpace s} {ρ : ℝ} (hρ0 : 0 < ρ) (ball : closedBall y₀ ρ ⊆ H.domain)
    (hL0 : ∀ q i, ((Emem i q).raw sign ⟨j.castSucc, 0⟩).lift =
      ((Eout q).raw sign ⟨j.castSucc, 0⟩).lift)
    (hL1 : ∀ q i c a, ((Emem i q).raw sign (PacketLabel.child j 0 c)).lift =
      ((Eout q).raw sign (PacketLabel.child j 0 a)).lift)
    (hlog : ∀ q i u z, z ∈ ((fam.test q).geometry.room sign j).domain →
      ((Emem i q).logarithm sign j j).jet u z = ((Eout q).logarithm sign j j).jet u z)
    (hzP : ∀ q, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Eout q).domain sign ⟨j.castSucc, 0⟩)
    (hzS : ∀ q, ∀ a ∈ (sourcePrefixTruncation (core H rm).tree sign j 0 M).terms,
      (fam.test q).admittedRegion Hth sign j .fringe ⊆
        (Eout q).domain sign (PacketLabel.child j 0 a))
    (hz0 : ∀ q i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign ⟨j.castSucc, 0⟩)
    (hz00 : ∀ q i, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign (PacketLabel.child j 0 0))
    (hzc : ∀ q i, ∀ c ∈ (trunc i).terms, (fam.test q).admittedRegion Hth sign j .fringe ⊆
      (Emem i q).domain sign (PacketLabel.child j 0 c))
    {D₀ Cinc gap Kρ : ℝ} (hD₀ : 1 ≤ D₀) (hgap : 0 < gap) (hKρ : 0 ≤ Kρ)
    (hbase : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖((Emem i q).raw sign (PacketLabel.child j 0 0)).jet w z‖ ≤ D₀ ∧
        ‖((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet w z -
          ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet w z‖ ≤ D₀)
    (hadmit : ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      (fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z) ∈
        closedBall y₀ (ρ / 2))
    (hinc : ∀ q, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
        ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ ≤
          Cinc * Real.exp (-gap *
            (((fam.test q).geometry.determination sign j).scale j z).re))
    (hρm : ∀ q i, ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe,
      ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
        ‖transitionRemainderJet (Emem i q) ⟨sign, j, 0, Mb⟩
          (insert 0 ((trunc i).terms.filter (0 < ·))) w z‖ ≤
            Kρ * Real.exp (-Mb * (((fam.test q).geometry.determination sign j).scale j z).re)) :
    ∀ (Mc : ℝ) (Hc : RateThreshold m), 0 ≤ Mc →
      (∀ e ∈ Hc.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) →
      (∀ q i, ∀ c ∈ (trunc i).terms.filter (0 < ·),
        ∀ z ∈ (fam.test q).admittedRegion Hth sign j .fringe, Hc.Ready (fam.test q).path z.re →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ O.derivatives.sup List.length →
          ‖((wordSplits w).map fun qp => transitionWeightJet (Emem i q) sign j c qp.1 z *
            ((Emem i q).raw sign (PacketLabel.child j 0 c)).jet qp.2 z).sum‖ ≤
              Mc * Real.exp (-(c - owningLossRate H y₀ ρ M (O.derivatives.sup List.length)
                (childrenGap trunc) gap) *
                (((fam.test q).geometry.determination sign j).scale j z).re)) →
      ∃ (Hout : RateThreshold m) (Kout : ℝ),
        (∀ e ∈ Hout.comparisons, ∃ t ∈ fam.threshold.comparisons, e.1 = t.1) ∧
        ∃ V : UniformTransition fam Eout ⟨sign, j, 0, M⟩ Hout Kout,
          V.truncation = sourcePrefixTruncation (core H rm).tree sign j 0 M := by
  classical
  set r := O.derivatives.sup List.length with hr
  have hwr : ∀ w ∈ O.derivatives, w.length ≤ r := fun w hw => Finset.le_sup (f := List.length) hw
  let ch : Fin s → Finset ℝ := fun i => (trunc i).terms.filter (0 < ·)
  obtain ⟨hcg, hgapc⟩ := childrenGap_spec trunc
  set cg := childrenGap trunc with hcgdef
  let minimum := ⌈(max 0 M + 1) / cg⌉₊
  obtain ⟨hN, T₁, hT₁0, hremN⟩ := Classical.choose_spec (Calculation.independent_remainder minimum
    H.domain_open H.analytic ball (half_pos hgap) zero_le_one M r (n + k))
  set N := Classical.choose (Calculation.independent_remainder minimum
    H.domain_open H.analytic ball (half_pos hgap) zero_le_one M r (n + k)) with hNdef
  have hrate : owningLossRate H y₀ ρ M r cg gap = 1 / ((N : ℝ) + 1) :=
    owningLossRate_eq H ball hgap M r cg
  intro Mc Hc hMc hHc hchild
  rw [hrate] at hchild
  set η : ℝ := 1 / ((N : ℝ) + 1) with hηdef
  have hη : 0 ≤ η := by positivity
  have hNη : (N : ℝ) * η ≤ 1 := by
    rw [hηdef, mul_one_div, div_le_one (by positivity)]
    linarith
  /- The retained exponents of the output. -/
  let St := sourcePrefixTruncation (core H rm).tree sign j 0 M
  have hcut : St.cutoff = max 0 M + 1 := rfl
  have hSlt : ∀ a ∈ St.terms, a < max 0 M + 1 := fun a ha => by
    have := ((St.exact_terms a).mp ha).2
    rwa [hcut] at this
  have hSb : ∀ a ∈ St.terms, a ≤ Mb := fun a ha => ((hSlt a ha).le).trans hMb
  have hSN : ∀ a ∈ St.terms, a < (N : ℝ) * cg := by
    intro a ha
    have hceil : (max 0 M + 1) / cg ≤ (minimum : ℝ) := Nat.le_ceil _
    have hmin : (minimum : ℝ) < N := by exact_mod_cast (le_max_left minimum r).trans_lt hN
    have : max 0 M + 1 < (N : ℝ) * cg := by
      have h1 : (max 0 M + 1) / cg < N := hceil.trans_lt hmin
      rwa [div_lt_iff₀ hcg] at h1
    exact (hSlt a ha).trans this
  have hhigh : ∀ a ∈ finiteTaylorExponents ch N, a ∉ St.terms → M + 1 ≤ a := by
    intro a ha haS
    unfold finiteTaylorExponents at ha
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp ha
    have hchildA := finiteTaylorExponent_mem_children H sign j trunc N u
    have hnot : ¬ finiteTaylorExponent u < St.cutoff := fun hlt =>
      haS ((St.exact_terms _).mpr ⟨hchildA, hlt⟩)
    rw [hcut] at hnot
    have := le_max_right 0 M
    linarith [not_lt.mp hnot]
  /- The coefficient constant. -/
  obtain ⟨K, hK0, hKbound⟩ := exists_coefficient_jet_bound H.domain_open H.analytic ball N r
    (n + k) (M := D₀) (by linarith)
  /- The scale threshold. -/
  let T₀ : ℝ := max T₁ (max (Real.log D₀) (max (2 * Real.log (max 1 Cinc) / gap)
    (max (2 * (|Real.log (6 / ρ)| + 1) / gap) 0)))
  obtain ⟨Hs, hHs, hscale⟩ := exists_scale_threshold fam T₀
  let Hout : RateThreshold m := ⟨Hth.comparisons ++ Hc.comparisons ++ Hs.comparisons⟩
  let Mp : ℝ := D₀ + Kρ + 1
  let Kout : ℝ := 1 + fiberConstant ch N r K Mc + substitutionJetConstant s N r K Mp * Kρ
  have hsub : ∀ q, (fam.test q).admittedRegion Hout sign j .fringe ⊆
      (fam.test q).admittedRegion Hth sign j .fringe := fun q z hz =>
    ⟨hz.1, hz.2.1, fun e he => hz.2.2 e (List.mem_append_left _ (List.mem_append_left _ he))⟩
  have hfringe : ∀ q, (fam.test q).admittedRegion Hout sign j .fringe ⊆
      ((fam.test q).geometry.room sign j).fringe := fun q z hz => hz.1
  refine ⟨Hout, Kout, ?_, ⟨{
    truncation := St
    truncation_terms := hSlt
    evaluation := fun q => transitionFormulaEvaluationOn (Eout q) ⟨sign, j, 0, M⟩ St.terms
      (hfringe q) ((hsub q).trans (hzP q)) (fun a ha => (hsub q).trans (hzS q a ha))
    estimate := ?_ }, rfl⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hHth e he
      · exact hHc e he
    · exact hHs e he
  intro q word hw z hz
  have hzth := hsub q hz
  have hzroom : z ∈ ((fam.test q).geometry.room sign j).domain := (hfringe q hz).1
  have hcReady : Hc.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_left _ (List.mem_append_right _ he))
  have hsReady : Hs.Ready (fam.test q).path z.re := fun e he =>
    hz.2.2 e (List.mem_append_right _ he)
  set Tsc := (((fam.test q).geometry.determination sign j).scale j z).re with hTsc
  have hT₀ : T₀ ≤ Tsc := hscale q sign j z hzroom hsReady
  have hT₁ : T₁ ≤ Tsc := (le_max_left _ _).trans hT₀
  have hTlog : Real.log D₀ ≤ Tsc := (le_max_left _ _).trans ((le_max_right _ _).trans hT₀)
  have hTinc : 2 * Real.log (max 1 Cinc) / gap ≤ Tsc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hT₀))
  have hTmar : 2 * (|Real.log (6 / ρ)| + 1) / gap ≤ Tsc :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hT₀)))
  have hT0 : 0 ≤ Tsc :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hT₀)))
  have hwlen : word.length ≤ r := hwr word hw
  /- Numerical consequences of the threshold. -/
  have hD₀exp : D₀ ≤ Real.exp (1 * Tsc) := by
    rw [one_mul]
    calc D₀ = Real.exp (Real.log D₀) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp Tsc := Real.exp_le_exp.mpr hTlog
  have hincSmall : Cinc * Real.exp (-gap * Tsc) ≤ Real.exp (-(gap / 2) * Tsc) := by
    have h1 : Cinc ≤ max 1 Cinc := le_max_right _ _
    have h2 : max 1 Cinc ≤ Real.exp ((gap / 2) * Tsc) := by
      calc max 1 Cinc = Real.exp (Real.log (max 1 Cinc)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp ((gap / 2) * Tsc) := by
            apply Real.exp_le_exp.mpr
            have := (div_le_iff₀ hgap).mp hTinc
            nlinarith
    calc Cinc * Real.exp (-gap * Tsc) ≤ Real.exp ((gap / 2) * Tsc) * Real.exp (-gap * Tsc) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg _)
      _ = Real.exp (-(gap / 2) * Tsc) := by rw [← Real.exp_add]; congr 1; ring
  have hmarSmall : 3 * Real.exp (-(gap / 2) * Tsc) < ρ / 2 := by
    have h1 : Real.log (6 / ρ) < (gap / 2) * Tsc := by
      have := (div_le_iff₀ hgap).mp hTmar
      have habs := le_abs_self (Real.log (6 / ρ))
      nlinarith
    have h2 : Real.exp (-(gap / 2) * Tsc) < ρ / 6 := by
      have h3 : Real.exp (-(gap / 2) * Tsc) = (Real.exp ((gap / 2) * Tsc))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h3]
      have h4 : 6 / ρ < Real.exp ((gap / 2) * Tsc) := by
        calc 6 / ρ = Real.exp (Real.log (6 / ρ)) := (Real.exp_log (by positivity)).symm
          _ < _ := Real.exp_lt_exp.mpr h1
      have h5 : (Real.exp ((gap / 2) * Tsc))⁻¹ < (6 / ρ)⁻¹ :=
        inv_strictAnti₀ (by positivity) h4
      calc (Real.exp ((gap / 2) * Tsc))⁻¹ < (6 / ρ)⁻¹ := h5
        _ = ρ / 6 := by rw [inv_div]
    linarith
  have hεle : Kρ * Real.exp (-Mb * Tsc) ≤ Kρ := by
    have : Real.exp (-Mb * Tsc) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ Mb := le_trans (by have := le_max_left 0 M; linarith) hMb
      nlinarith)
    exact mul_le_of_le_one_right hKρ this
  have hε0 : 0 ≤ Kρ * Real.exp (-Mb * Tsc) := by positivity
  /- Admission of both tuples. -/
  have hyball := hadmit q z hzth
  have hincz := (hinc q z hzth).trans hincSmall
  have hU1 : (fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z) ∈ H.domain :=
    ball (closedBall_subset_closedBall (by linarith) hyball)
  have hU0 : (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) ∈ H.domain := by
    apply ball
    rw [mem_closedBall]
    have hsplit : (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z) =
        (fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z) +
          (fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z) := by
      funext i
      simp
    rw [hsplit]
    calc dist (_ + _) y₀ ≤ dist (fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z) y₀ +
          ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ := by
          rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
          exact norm_add_le _ _
      _ ≤ ρ / 2 + ρ / 2 := by
          refine add_le_add (mem_closedBall.mp hyball) ?_
          have := hmarSmall
          have := Real.exp_nonneg (-(gap / 2) * Tsc)
          linarith
      _ = ρ := by ring
  /- The output's jet as its transition remainder, and the owning estimate. -/
  rw [transitionFormula_jet_eq_on ⟨sign, j, 0, M⟩ St.terms (hfringe q) _ word hz]
  have hmain := owning_transition_at H rm (Eout q) (fun i => Emem i q) sign j trunc N hcg hgapc
    St.terms hSb hSN hhigh hzroom (hL0 q) (fun i c a => hL1 q i c a) (fun i u => hlog q i u z hzroom)
    (hzP q hzth) (fun a ha => hzS q a ha hzth) (fun i => hz0 q i hzth) (fun i => hz00 q i hzth)
    (fun i c hc => hzc q i c hc hzth) hU0 hU1 (r := r) (Tsc := Tsc) (K := K) (Mc := Mc) (η := η)
    (ε := Kρ * Real.exp (-Mb * Tsc)) (Mp := Mp) hK0 hMc hη hT0 hNη hε0 (by linarith)
    (fun g V hV hxV hg hmaps hcast hnat w' hw' => by
      have hjets : ∀ (j' : Fin (s + s)) (w'' : List (ComplexDerivativeSlot (n + k))),
          1 ≤ w''.length → w''.length ≤ r →
            ‖complexIndependentJet w'' (fun x => g x j') ((fam.test q).input z)‖ ≤
              Real.exp (1 * Tsc) := by
        intro j' w'' _ hw''
        refine Fin.addCases (fun i => ?_) (fun i => ?_) j'
        · rw [hcast i w'']
          exact (hbase q i z hzth w'' hw'').1.trans hD₀exp
        · rw [hnat i w'']
          exact (hbase q i z hzth w'' hw'').2.trans hD₀exp
      have hbaseval : base (g ((fam.test q).input z)) =
          fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z :=
        funext fun i => hcast i []
      have hincval : increment (g ((fam.test q).input z)) =
          fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z :=
        funext fun i => hnat i []
      refine hremN Tsc hT₁ g V ((fam.test q).input z) hV hxV hg hmaps hjets ?_ ?_ w' hw'
      · rw [hincval]
        exact hincz
      · rw [hbaseval, hincval]
        have h1 := mem_closedBall.mp hyball
        have h2 : 3 * ‖(fun i => ((Emem i q).raw sign ⟨j.castSucc, 0⟩).jet [] z -
            ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z)‖ < ρ / 2 := by
          have := hincz
          linarith
        linarith)
    (fun g V hV hxV hg hmaps hcoord p hp color w' hw' => by
      have hgx : g ((fam.test q).input z) ∈ closedBall y₀ ρ := by
        have : g ((fam.test q).input z) =
            fun i => ((Emem i q).raw sign (PacketLabel.child j 0 0)).jet [] z :=
          funext fun i => hcoord i []
        rw [this]
        exact closedBall_subset_closedBall (by linarith) hyball
      exact hKbound g V ((fam.test q).input z) hV hxV hg hmaps hgx
        (fun i w'' _ hw'' => by rw [hcoord i w'']; exact (hbase q i z hzth w'' hw'').1)
        p hp color w' hw')
    (fun i w' hw' => hρm q i z hzth w' hw')
    (fun i c hc w' hw' => hchild q i c hc z hzth hcReady w' hw')
    (fun i w' hw' => by
      have := (hbase q i z hzth w' hw').2
      linarith)
    word hwlen
  refine hmain.trans ?_
  have hexpMb : Real.exp (-Mb * Tsc) ≤ Real.exp (-M * Tsc) := by
    apply Real.exp_le_exp.mpr
    have : M ≤ Mb := le_trans (by have := le_max_right 0 M; linarith) hMb
    nlinarith
  have hsubst0 : 0 ≤ substitutionJetConstant s N r K Mp :=
    (substitutionJetConstant_positive hK0 (by linarith)).le
  calc (1 + fiberConstant ch N r K Mc) * Real.exp (-M * Tsc) +
        substitutionJetConstant s N r K Mp * (Kρ * Real.exp (-Mb * Tsc))
      ≤ (1 + fiberConstant ch N r K Mc) * Real.exp (-M * Tsc) +
        substitutionJetConstant s N r K Mp * (Kρ * Real.exp (-M * Tsc)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexpMb hKρ)
          hsubst0)
    _ = Kout * Real.exp (-M * Tsc) := by ring

#print axioms exists_scale_threshold
#print axioms finiteTaylorExponent_mem_children
#print axioms owningLossRate_eq
#print axioms owning_uniformTransition

end Hilbert16.CleanRoom.PositiveAnalytic
