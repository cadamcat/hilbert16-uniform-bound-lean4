import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Growth of the actual finite terminal source expansion -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem polyTerminalCoefficient_jets_bounded
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι) :
    ∃ D : ℝ, 1 ≤ D ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
          t.sign t.band α M).terms)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).domain →
        ‖complexIndependentJet word
          (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
            (castLeaf (PacketLabel.child t.band α a) hlast)).value (ordinaryProjection y))
          ((A_base.test i).input z)‖ ≤ D := by
  classical
  let Rc := polyTransitionClosure A.toPacketTuple p R
  let OReq := polyOrdinarySourceRequest A.toPacketTuple p Rc
  let Prep := commonSourcePreparation A OReq
  obtain ⟨K, hK, hKroom, hKdomain⟩ :=
    polyOrdinarySourceRoom_recursiveTerminal_compact A.toPacketTuple p Rc
  rcases hsrc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsrcLarge, _⟩
  have hPrepLarge : Q.ordinary.larger ⊆ Prep.request.ordinary.larger := by
    change Q.ordinary.larger ⊆ (polyPrepReq A.toPacketTuple A.evaluationMap p R).ordinary.larger
    exact hsrcLarge
  rcases Prep.refines with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPrepRefinesLarge, _⟩
  have hQK : Q.ordinary.larger ⊆ K := by
    have hSourceRoom : Prep.request.ordinary.larger ⊆
        (polyOrdinarySourceRoom A.toPacketTuple p Rc).larger := by
      change Prep.request.ordinary.larger ⊆ OReq.ordinary.larger
      exact hPrepRefinesLarge
    exact hPrepLarge.trans (hSourceRoom.trans hKroom)
  let leaves := polyRecursiveTerminalLeaves A.toPacketTuple p Rc
  have hleafDomain : ∀ x ∈ leaves,
      K ⊆ (polyTerminalCoefficient A.toPacketTuple x.1 x.2.1 x.2.2).domain := by
    intro x hx
    rcases x with ⟨q₀, sign₀, ν₀⟩
    dsimp [leaves, polyRecursiveTerminalLeaves] at hx
    obtain ⟨t₀, ht₀, hx⟩ := List.mem_flatMap.mp hx
    by_cases hlast₀ : t₀.band.val + 1 = m
    · rw [dif_pos hlast₀] at hx
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨a, ha, hEq⟩ := List.mem_map.mp hx
      cases hEq
      exact hKdomain t₀ ht₀ hlast₀ v.1 v.2.1 v.2.2 hv a
        (Finset.mem_toList.mp ha)
    · rw [dif_neg hlast₀] at hx
      simp at hx
  let S : Finset
      ((PacketPolynomial s × Bool × Space m) × List (ComplexDerivativeSlot (n + k))) :=
    leaves.toFinset ×ˢ R.derivatives
  let bound : ((PacketPolynomial s × Bool × Space m) ×
      List (ComplexDerivativeSlot (n + k))) → ℝ := fun x =>
    if hx : x.1 ∈ leaves.toFinset then
      max 1 (ordinaryCoefficient_jet_bounded (k := k)
        (polyTerminalCoefficient A.toPacketTuple x.1.1 x.1.2.1 x.1.2.2) hK
        (hleafDomain x.1 (List.mem_toFinset.mp hx)) x.2).choose
    else 1
  have hbound_ge : ∀ x, 1 ≤ bound x := by
    intro x
    dsimp [bound]
    split
    · exact le_max_left _ _
    · exact le_rfl
  let D := 1 + ∑ x ∈ S, bound x
  have hD : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
      (le_trans zero_le_one (hbound_ge x)))
  refine ⟨D, hD, ?_⟩
  intro t ht hlast q α M hq a ha i word hw z hz
  have htClosure : t ∈ Rc.transitions := (polyTransitionClosure_refines
    A.toPacketTuple p R).2.2.2.2.2.2.1 t ht
  let leaf : PacketPolynomial s × Bool × Space m :=
    (q, t.sign, castLeaf (PacketLabel.child t.band α a) hlast)
  have hleaf : leaf ∈ leaves := by
    dsimp [leaf, leaves, polyRecursiveTerminalLeaves]
    apply List.mem_flatMap.mpr
    refine ⟨t, htClosure, ?_⟩
    rw [dif_pos hlast]
    apply List.mem_flatMap.mpr
    refine ⟨(q, α, M), hq, ?_⟩
    apply List.mem_map.mpr
    exact ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  have hleafFin : leaf ∈ leaves.toFinset := List.mem_toFinset.mpr hleaf
  have hwordFin : word ∈ R.derivatives := hw
  have hmemS : (leaf, word) ∈ S := Finset.mem_product.mpr ⟨hleafFin, hwordFin⟩
  have hvalue := (A_base.test i).room_ordinary_range hz
  have hprojK : ordinaryProjection ((A_base.test i).input z) ∈ K := by
    rw [ordinaryProjection_test_input]
    exact hQK hvalue.2
  let cbound := ordinaryCoefficient_jet_bounded (k := k)
    (polyTerminalCoefficient A.toPacketTuple q t.sign
      (castLeaf (PacketLabel.child t.band α a) hlast)) hK
    (hleafDomain leaf (List.mem_toFinset.mp hleafFin)) word
  have hboundEq : bound (leaf, word) = max 1 cbound.choose := by
    dsimp [bound]
    rw [dif_pos hleafFin]
  have hsum := Finset.single_le_sum (f := bound)
    (fun x _ => le_trans zero_le_one (hbound_ge x)) hmemS
  have hboundD : bound (leaf, word) ≤ D := by
    dsimp [D]
    linarith
  calc
    _ ≤ cbound.choose := cbound.choose_spec ((A_base.test i).input z) hprojK
    _ ≤ max 1 cbound.choose := le_max_right _ _
    _ = bound (leaf, word) := hboundEq.symm
    _ ≤ D := hboundD

/- Source: 04-calculus.tex:46–49,291–309.
Use the compact ordinary coefficient jet bound and the weight small-loss
estimate with eta=1. Each requested split word is requested by sublist
closure and hsrc. The coefficient bound times the weight factor is
polySourceChildWeightFactor at K=log(coefficient bound). Its finite
envelope and the child count give one constant for the entire sum.
For every original child a, childLowerBound_le gives
1-a<=1-min 0(childLowerBound); the owning phase is nonnegative.
No above-budget premise is used, and no next-band growth is required.
-/
/-- Every finite terminal source expansion has the exact support growth
envelope, including its children below the source budget.
Source: 04-calculus.tex:46–49,291–309. -/
theorem polyTerminalSourceExpansion_growth
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) :
    ∃ (H : RateThreshold m) (D : ℝ), 0 ≤ D ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A_base.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions)
        (hlast : t.band.val + 1 = m) (q : PacketPolynomial s)
        (α : Space t.band.val) (M : ℝ)
        (_hq : (q, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
          t.prefixValues t.budget)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        B_base.threshold.Ready (A_base.test i).path z.re →
        H.Ready (A_base.test i).path z.re →
        ‖∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α M).terms,
          ((wordSplits word).map fun uv =>
            transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z)).sum‖ ≤
          D * Real.exp ((1 - min 0
              (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α)) *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  obtain ⟨Dcoef, hDcoef, hcoeff⟩ :=
    polyTerminalCoefficient_jets_bounded A p hsrc A_base
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss B_base 1 (by norm_num)
  let L := transitionWeightLossThreshold A_base 1
  let H : RateThreshold m := ⟨B_base.threshold.comparisons ++ L.comparisons⟩
  obtain ⟨Denv, hDenv, hfinite⟩ :=
    polySourceChild_finite_bounds A.toPacketTuple p R B (Real.log Dcoef)
  have hDcoef_pos : 0 < Dcoef := lt_of_lt_of_le (by norm_num) hDcoef
  refine ⟨H, Denv ^ 2, by positivity, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B_base.threshold_expressions e he
    · exact transitionWeightLossThreshold_expressions A_base 1 e he
  · intro t ht hlast q α M hq i word hw z hz hready hH
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    let terms := (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
      t.sign t.band α M).terms
    have hRtoQ : ∀ u : List (ComplexDerivativeSlot (n + k)),
        u ∈ R.derivatives → u ∈ Q.derivatives := by
      intro u hu
      exact hsrc.2.2.1 (((polyOrdinaryEvaluationMap A p).refines R).2.2.1 hu)
    have hLready : L.Ready (A_base.test i).path z.re := by
      intro e he
      exact hH e (List.mem_append_right _ he)
    have hbelow : z ∈ ((A_base.test i).geometry.room t.sign t.band).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hS : 0 ≤ S :=
      (A_base.test i).geometry.scale_re_positive le_rfl hz.1 |>.le
    rcases hfinite t ht q α M hq with ⟨hcard, hfactor⟩
    have hchild : ∀ a ∈ terms,
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
            complexIndependentJet uv.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value
                (ordinaryProjection y)) ((A_base.test i).input z)).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
            Real.exp ((1 - a) * S) := by
      intro a ha
      have hterms :
          ((wordSplits word).map fun uv =>
            ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z)‖).sum ≤
          polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
            Real.exp ((1 - a) * S) := by
        calc
          _ ≤ ((wordSplits word).map fun uv =>
              transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Dcoef *
                Real.exp ((1 - a) * S)).sum := by
                apply list_sum_le_sum_map
                intro uv huv
                have hsplit := wordSplits_sublist word uv huv
                have hweightWordR := R.derivatives_sublist word hw uv.1 hsplit.1
                have hcoefficientWordR := R.derivatives_sublist word hw uv.2 hsplit.2
                have hweightWord := hRtoQ uv.1 hweightWordR
                have hwt := hweight i t.sign t.band a uv.1 hweightWord z hbelow
                  hready hLready
                rw [show -(a - 1) *
                    (((A_base.test i).geometry.determination t.sign t.band).scale
                      t.band z).re = (1 - a) * S by
                      dsimp [S]
                      ring] at hwt
                have hcoef := hcoeff t ht hlast q α M hq a ha i uv.2
                  hcoefficientWordR z hz.1
                rw [norm_mul]
                calc
                  _ ≤ (transitionWeightJetFactor F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1) *
                        Real.exp ((1 - a) * S)) * Dcoef :=
                    mul_le_mul hwt hcoef (norm_nonneg _)
                      (mul_nonneg (transitionWeightJetFactor_nonneg F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1)) (Real.exp_nonneg _))
                  _ = transitionWeightJetFactor F t.band uv.1 a B
                        (((m : ℝ) + 1) * Real.exp 1) * Dcoef *
                        Real.exp ((1 - a) * S) := by ring
          _ = (((wordSplits word).map fun uv =>
                transitionWeightJetFactor F t.band uv.1 a B
                  (((m : ℝ) + 1) * Real.exp 1) * Dcoef).sum) *
              Real.exp ((1 - a) * S) := by
                have hsum_mul : ∀ l : List ℝ, ∀ c : ℝ,
                    l.sum * c = (l.map fun x => x * c).sum := by
                  intro l
                  induction l with
                  | nil => intro c; simp
                  | cons x xs ih =>
                    intro c
                    rw [List.sum_cons, List.map_cons, List.sum_cons, add_mul, ih]
                simpa only [List.map_map, Function.comp_def] using
                  (hsum_mul ((wordSplits word).map fun uv =>
                    transitionWeightJetFactor F t.band uv.1 a B
                      (((m : ℝ) + 1) * Real.exp 1) * Dcoef)
                    (Real.exp ((1 - a) * S))).symm
          _ = polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
                Real.exp ((1 - a) * S) := by
                simp [polySourceChildWeightFactor, Real.exp_log hDcoef_pos]
      exact (norm_list_sum_le_map (wordSplits word) (fun uv =>
        transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
              (castLeaf (PacketLabel.child t.band α a) hlast)).value
              (ordinaryProjection y)) ((A_base.test i).input z))).trans hterms
    have hlower : ∀ a ∈ terms,
        1 - a ≤ 1 - min 0
          (childLowerBound (polyRawFamily A.toPacketTuple q).tree t.sign t.band α) := by
      intro a ha
      have hchildMem := ((sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple q).tree t.sign t.band α M).exact_terms a).mp ha |>.1
      have hbound := childLowerBound_le
        (polyRawFamily A.toPacketTuple q).tree t.sign t.band α hchildMem
      have hmin : min 0 (childLowerBound
          (polyRawFamily A.toPacketTuple q).tree t.sign t.band α) ≤ a :=
        (min_le_right 0 _).trans hbound
      linarith
    calc
      _ ≤ ∑ a ∈ terms,
          ‖((wordSplits word).map fun uv =>
            transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z)).sum‖ :=
        norm_sum_le _ _
      _ ≤ ∑ a ∈ terms, Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α)) * S) := by
        apply Finset.sum_le_sum
        intro a ha
        have hlocal := hchild a ha
        have hfactorle := hfactor a ha word hw
        have hexp := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (hlower a ha) hS)
        calc
          _ ≤ polySourceChildWeightFactor F t.band a B (Real.log Dcoef) word *
                Real.exp ((1 - a) * S) := hlocal
          _ ≤ Denv * Real.exp ((1 - a) * S) :=
                mul_le_mul_of_nonneg_right hfactorle (Real.exp_nonneg _)
          _ ≤ Denv * Real.exp
                ((1 - min 0 (childLowerBound (polyRawFamily A.toPacketTuple q).tree
                  t.sign t.band α)) * S) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (terms.card : ℝ) * (Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α)) * S)) := by simp
      _ ≤ Denv * (Denv * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α)) * S)) :=
        mul_le_mul_of_nonneg_right hcard (mul_nonneg (by linarith) (Real.exp_nonneg _))
      _ = Denv ^ 2 * Real.exp
          ((1 - min 0 (childLowerBound (polyRawFamily A.toPacketTuple q).tree
            t.sign t.band α)) * S) := by ring

end Hilbert16.PacketCalculus.SourceAlgebra
