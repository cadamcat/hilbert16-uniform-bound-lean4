import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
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
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.OrdinaryCoefficientJetBound
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.PolySourceChildFiniteBounds
import Hilbert16.PacketCalculus.Pending.PolySourceMargin
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Weighted recursive terminal children above their actual budgets -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem list_sum_map_mul_const {α : Type} (L : List α)
    (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_map_le {α : Type} (L : List α) (f g : α → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem polyRecursiveTerminalCoefficients_bounded_local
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
  let Leaves := polyRecursiveTerminalLeaves A.toPacketTuple p R
  obtain ⟨K, hK, hRoom, hKleaf⟩ :=
    polyOrdinarySourceRoom_recursiveTerminal_compact A.toPacketTuple p Rc
  have hprep : (polyOrdinarySourceRequest A.toPacketTuple p Rc).Refines
      (polyPrepReq A.toPacketTuple A.evaluationMap p R) :=
    (commonSourcePreparation { A.toPacketTuple with evaluationMap := A.evaluationMap }
      (polyOrdinarySourceRequest A.toPacketTuple p Rc)).refines
  have hQK : ∀ w ∈ Q.ordinary.larger, w ∈ K := by
    intro w hw
    exact hRoom (hprep.2.2.2.2.2.2.2.2.2.2.2.2.1
      (hsrc.2.2.2.2.2.2.2.2.2.2.2.2.1 hw))
  have hLeafDomain : ∀ x : PacketPolynomial s × Bool × Space m, x ∈ Leaves →
      K ⊆ (polyTerminalCoefficient A.toPacketTuple x.1 x.2.1 x.2.2).domain := by
    intro x hx
    have hx' : x ∈ R.transitions.flatMap (fun t =>
        if hlast : t.band.val + 1 = m then
          (polyTransitionSources A.toPacketTuple t.sign p t.band t.prefixValues t.budget).flatMap
            fun v => (sourcePrefixTruncation (polyRawFamily A.toPacketTuple v.1).tree
              t.sign t.band v.2.1 v.2.2).terms.toList.map fun a =>
                (v.1, t.sign, castLeaf (PacketLabel.child t.band v.2.1 a)
                  (by simp [PacketLabel.child, hlast]))
        else []) := by
      simpa [Leaves, polyRecursiveTerminalLeaves] using hx
    obtain ⟨t, ht, hx⟩ := List.mem_flatMap.mp hx'
    by_cases hlast : t.band.val + 1 = m
    · rw [dif_pos hlast] at hx
      obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact hKleaf t (by simpa [polyTransitionClosure, Rc] using ht) hlast
        v.1 v.2.1 v.2.2 hv a (Finset.mem_toList.mp ha)
    · rw [dif_neg hlast] at hx
      simp at hx
  let f : ((PacketPolynomial s × Bool × Space m) ×
      List (ComplexDerivativeSlot (n + k))) → ℝ := fun x =>
    if hx : x.1 ∈ Leaves.toFinset then
      max 1 (ordinaryCoefficient_jet_bounded
        (polyTerminalCoefficient A.toPacketTuple x.1.1 x.1.2.1 x.1.2.2)
        hK (hLeafDomain x.1 (List.mem_toFinset.mp hx)) x.2).choose
    else 1
  have hf1 : ∀ x, 1 ≤ f x := by
    intro x
    dsimp only [f]
    split
    · exact le_max_left _ _
    · exact le_rfl
  have hfnn : ∀ x, 0 ≤ f x := fun x => le_trans zero_le_one (hf1 x)
  let Index : Finset (((PacketPolynomial s × Bool × Space m) ×
      List (ComplexDerivativeSlot (n + k)))) := Leaves.toFinset ×ˢ R.derivatives
  let D₀ : ℝ := 1 + ∑ x ∈ Index, f x
  have hD₀ : 1 ≤ D₀ := by
    dsimp [D₀]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hfnn x)
  refine ⟨D₀, hD₀, ?_⟩
  intro t ht hlast q α M hq a ha i word hw z hz
  let leaf : PacketPolynomial s × Bool × Space m :=
    (q, t.sign, castLeaf (PacketLabel.child t.band α a) hlast)
  have hleaf : leaf ∈ Leaves := by
    dsimp [leaf, Leaves, polyRecursiveTerminalLeaves]
    apply List.mem_flatMap.mpr
    refine ⟨t, ht, ?_⟩
    rw [dif_pos hlast]
    apply List.mem_flatMap.mpr
    refine ⟨(q, α, M), hq, ?_⟩
    apply List.mem_map.mpr
    exact ⟨a, Finset.mem_toList.mpr ha, rfl⟩
  have hleafFin : leaf ∈ Leaves.toFinset := List.mem_toFinset.mpr hleaf
  have hord : z ∈ (A_base.test i).ordinary.domain ∧
      (A_base.test i).ordinary.value z ∈ Q.ordinary.larger :=
    (A_base.test i).room_ordinary_range hz
  have hordK : (A_base.test i).ordinary.value z ∈ K := hQK _ hord.2
  have hproj : ordinaryProjection ((A_base.test i).input z) =
      (A_base.test i).ordinary.value z := ordinaryProjection_test_input _ _
  let coefficient := polyTerminalCoefficient A.toPacketTuple q t.sign
    (castLeaf (PacketLabel.child t.band α a) hlast)
  have hjet := (ordinaryCoefficient_jet_bounded coefficient hK
    (hLeafDomain leaf hleaf) word).choose_spec ((A_base.test i).input z) (by
      rw [hproj]
      exact hordK)
  have hfx : f (leaf, word) = max 1
      (ordinaryCoefficient_jet_bounded coefficient hK
        (hLeafDomain leaf hleaf) word).choose := by
    dsimp only [f]
    rw [dif_pos hleafFin]
  have hsum : f (leaf, word) ≤ ∑ x ∈ Index, f x := by
    apply Finset.single_le_sum (fun x _ => hfnn x)
    exact Finset.mem_product.mpr ⟨hleafFin, hw⟩
  change ‖complexIndependentJet word
    (fun y => coefficient.value (ordinaryProjection y)) ((A_base.test i).input z)‖ ≤ D₀
  calc
    _ ≤ (ordinaryCoefficient_jet_bounded coefficient hK
        (hLeafDomain leaf hleaf) word).choose := hjet
    _ ≤ max 1 (ordinaryCoefficient_jet_bounded coefficient hK
        (hLeafDomain leaf hleaf) word).choose := le_max_right _ _
    _ = f (leaf, word) := hfx.symm
    _ ≤ ∑ x ∈ Index, f x := hsum
    _ ≤ D₀ := le_add_of_nonneg_left (by norm_num)

/- Source: 04-calculus.tex:46–49,299–309.
Take a finite coefficient bound over the recursive terminal leaves and derivative words
on the compact ordinary source room.
Use transitionWeightJet_family_small_loss at the positive polySourceMargin;
sublist closure requests both halves of each Leibniz split and hsrc refines
their weight words into Q. The same recursive budget supplies delta<=a-M.
The factor polySourceChildWeightFactor at K=log D has exp K=D; its finite
envelope gives one common prefactor for all actual source children and words.
Keep the weight threshold and its original comparison provenance. No next-band
growth estimate, side-weight premise or newly assumed compact domain is used.
-/
/-- Every added terminal child has the requested exponential decay after
the actual finite ordinary-domain preparation.
Source: 04-calculus.tex:46–49,299–309. -/
theorem polyTerminalChildren_weighted_bound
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
        (a : ℝ) (_ha : a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple q).tree
          t.sign t.band α M).terms) (_habove : M < a)
        (i : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe →
        B_base.threshold.Ready (A_base.test i).path z.re →
        H.Ready (A_base.test i).path z.re →
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
            complexIndependentJet uv.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value (ordinaryProjection y))
              ((A_base.test i).input z)).sum‖ ≤
          D * Real.exp (-M *
            (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  let δ := polySourceMargin A.toPacketTuple p R
  obtain ⟨D₀, hD₀, hcoeff⟩ :=
    polyRecursiveTerminalCoefficients_bounded_local A p hsrc A_base
  have hδspec := polySourceMargin_spec A.toPacketTuple p R
  have hδ : 0 < δ := by simpa [δ] using hδspec.1
  obtain ⟨B, hB, hweight⟩ :=
    transitionWeightJet_family_small_loss B_base δ hδ
  obtain ⟨D, hD, hfactor⟩ :=
    polySourceChild_finite_bounds A.toPacketTuple p R B (Real.log D₀)
  have hD₀pos : 0 < D₀ := by linarith
  have hprepR : R.Refines (polyPrepReq A.toPacketTuple A.evaluationMap p R) := by
    simpa [polyPrepReq] using (polyOrdinaryEvaluationMap A p).refines R
  refine ⟨transitionWeightLossThreshold A_base δ, D, le_trans zero_le_one hD, ?_, ?_⟩
  · intro e he
    exact transitionWeightLossThreshold_expressions A_base δ e he
  · intro t ht hlast q α M hq a ha habove i word hw z hz hb hready
    let S := (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re
    have hgap : δ ≤ a - M := by
      simpa [δ] using hδspec.2.2 t ht (q, α, M) hq a ha habove
    have hfactorBound := (hfactor t ht q α M hq).2 a ha word hw
    have hsum :
        ‖((wordSplits word).map fun uv =>
          transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
            complexIndependentJet uv.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                (castLeaf (PacketLabel.child t.band α a) hlast)).value (ordinaryProjection y))
              ((A_base.test i).input z)).sum‖ ≤
          polySourceChildWeightFactor F t.band a B (Real.log D₀) word *
            Real.exp (-M * S) := by
      have hterm : ∀ uv ∈ wordSplits word,
          ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
              complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z)‖ ≤
            (transitionWeightJetFactor F t.band uv.1 a B
              (((m : ℝ) + 1) * Real.exp 1) * Real.exp (Real.log D₀)) *
              Real.exp (-M * S) := by
        intro uv huv
        have hsub := wordSplits_sublist word uv huv
        have hw₁R := R.derivatives_sublist word hw uv.1 hsub.1
        have hw₂R := R.derivatives_sublist word hw uv.2 hsub.2
        have hw₁Q : uv.1 ∈ Q.derivatives :=
          hsrc.2.2.1 (hprepR.2.2.1 hw₁R)
        have hwt := hweight i t.sign t.band a uv.1 hw₁Q z
          (BandRoom.fringe_subset_belowSide _ hz) hb hready
        have hcoef := hcoeff t ht hlast q α M hq a ha i uv.2 hw₂R z hz.1
        have hS : 0 ≤ S :=
          packetTestScale_nonneg (A_base.test i) t.sign t.band z hz.1
        have hrate : M ≤ a - δ := by linarith
        have hexp : Real.exp (-(a - δ) * S) ≤ Real.exp (-M * S) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_right hrate hS
          nlinarith
        have hfac : 0 ≤ transitionWeightJetFactor F t.band uv.1 a B
            (((m : ℝ) + 1) * Real.exp 1) :=
          transitionWeightJetFactor_nonneg F t.band uv.1 a B
            (((m : ℝ) + 1) * Real.exp 1)
        calc
          _ = ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z‖ *
              ‖complexIndependentJet uv.2
                (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                  (castLeaf (PacketLabel.child t.band α a) hlast)).value
                  (ordinaryProjection y)) ((A_base.test i).input z)‖ := norm_mul _ _
          _ ≤ (transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-(a - δ) * S)) * D₀ :=
            mul_le_mul (by simpa [S] using hwt) hcoef (norm_nonneg _)
              (mul_nonneg hfac (Real.exp_nonneg _))
          _ ≤ (transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-M * S)) * D₀ := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left hexp hfac
            · exact le_trans zero_le_one hD₀
          _ = (transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (Real.log D₀)) *
              Real.exp (-M * S) := by
            rw [Real.exp_log hD₀pos]
            ring
      calc
        _ ≤ ((wordSplits word).map fun uv =>
              ‖transitionWeightJet (E_base i) t.sign t.band a uv.1 z *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A.toPacketTuple q t.sign
                    (castLeaf (PacketLabel.child t.band α a) hlast)).value
                    (ordinaryProjection y)) ((A_base.test i).input z)‖).sum :=
          norm_list_sum_le_map _ _
        _ ≤ ((wordSplits word).map fun uv =>
              (transitionWeightJetFactor F t.band uv.1 a B
                (((m : ℝ) + 1) * Real.exp 1) * Real.exp (Real.log D₀)) *
                Real.exp (-M * S)).sum :=
          list_sum_map_le _ _ _ hterm
        _ = polySourceChildWeightFactor F t.band a B (Real.log D₀) word *
              Real.exp (-M * S) := by
          rw [list_sum_map_mul_const]
          simp [polySourceChildWeightFactor]
    calc
      _ ≤ polySourceChildWeightFactor F t.band a B (Real.log D₀) word *
          Real.exp (-M * S) := hsum
      _ ≤ D * Real.exp (-M * S) :=
        mul_le_mul_of_nonneg_right hfactorBound (Real.exp_nonneg _)

end Hilbert16.PacketCalculus.SourceAlgebra
