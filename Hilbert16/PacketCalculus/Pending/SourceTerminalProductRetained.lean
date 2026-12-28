import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.PacketCalculus.Pending.SourceProductRegroup
import Hilbert16.PacketCalculus.Pending.SourceTerminalDomains
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.PacketCalculus.SourceProductExpansions
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.FormalArray
/-! # Retained terminal product jets with their original coefficient domains -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

set_option maxHeartbeats 2000000

private theorem probe_list_sum_finset_comm {ι κ : Type} (l : List ι) (s : Finset κ)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (l.map fun x => f x i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

private theorem probe_list_finset_sum_comm' {ι κ : Type} [Fintype κ] (l : List ι)
    (f : ι → κ → ℂ) :
    (l.map fun x => ∑ i : κ, f x i).sum = ∑ i : κ, (l.map fun x => f x i).sum :=
  probe_list_sum_finset_comm l Finset.univ f

private theorem probe_rpi_transport {Tag : Type} {m n k : ℕ} {b : Space n}
    (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d d' : Fin (m + 1)) (h : d = d') (μ : Space d.val)
    (G : Space d'.val × Space d'.val → ℂ) :
    ∑ x : RawProductIndex A B sign d' (fun i => μ (Fin.cast (congrArg Fin.val h).symm i)),
        G x.val =
      ∑ x : RawProductIndex A B sign d μ,
        G (fun i => x.val.1 (Fin.cast (congrArg Fin.val h).symm i),
          fun i => x.val.2 (Fin.cast (congrArg Fin.val h).symm i)) := by
  subst h
  rfl

/- Source: 04-calculus.tex:46–49,245–268,280–313.
Use polySourceTerminalCoefficient_domain for EVERY actual product child and
polyTerminalCoefficient_mul_jet_eq on its produced ordinary domain. Transport
the full Fin.last m/castLeaf fiber to Space(t.band.val+1) using hlast and the
inverse coordinate transport. Apply rawProduct_source_children_regroup to the
combined weighted terminal pair value, and interchange the finite split sums.
The inverse snoc/init/last identities retain every reachable branch, including
zero coefficients. No new ordinary domain assumption is made.
-/
/-- The retained terminal product expansion is exactly the retained pair sum
of its original ordinary coefficients on their produced domains.
Source: 04-calculus.tex:46–49,245–268,280–313. -/
theorem polySourceTerminalProduct_retained
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hmul : (.mul f g, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ ((A_base.test i).geometry.room t.sign t.band).domain) :
    polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
      (.mul f g) α M word z =
    ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.castSucc α,
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple f).tree
          t.sign t.band u.val.1 (sourceFactorBudget (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 M)).terms.attach,
        ∑ c ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple g).tree
            t.sign t.band u.val.2 (sourceFactorBudget (polyRawFamily A.toPacketTuple f).tree
              t.sign t.band u.val.1 M)).terms.attach,
          if a.val + c.val ∈ (sourcePrefixTruncation
              (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms
          then polySourceTerminalProductPairJet A.toPacketTuple (E_base i) t.sign t.band hlast
            f g α u a.val c.val word z else 0 := by
  classical
  have hd : t.band.succ = Fin.last m := Fin.ext (by simp [hlast])
  let cst : Space (t.band.val + 1) → Space m := fun β i =>
    β (Fin.cast (congrArg Fin.val hd).symm i)
  let value : Space (t.band.val + 1) × Space (t.band.val + 1) → ℂ := fun pr =>
    ((wordSplits word).map fun uv =>
      ((wordSplits uv.2).map fun vw =>
        transitionWeightJet (E_base i) t.sign t.band (pr.1 (Fin.last _) + pr.2 (Fin.last _))
            uv.1 z *
          (complexIndependentJet vw.1
              (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign (cst pr.1)).value
                (ordinaryProjection y)) ((A_base.test i).input z) *
            complexIndependentJet vw.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign (cst pr.2)).value
                (ordinaryProjection y)) ((A_base.test i).input z))).sum).sum
  have hleft : polySourceTerminalExpansionJet A.toPacketTuple (E_base i) t.sign t.band hlast
        (.mul f g) α M word z =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A.toPacketTuple (.mul f g)).tree
          t.sign t.band α M).terms,
        ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.succ (Fin.snoc α a),
          value u.val := by
    unfold polySourceTerminalExpansionJet
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro a _
    have hdom := polySourceTerminalCoefficient_domain A p hsrc A_base t ht hlast (.mul f g)
      α M hmul a.val a.property i hz
    rw [← ordinaryProjection_test_input] at hdom
    have hexp : ∀ uv ∈ wordSplits word,
        transitionWeightJet (E_base i) t.sign t.band a.val uv.1 z *
          complexIndependentJet uv.2
            (fun y => (polyTerminalCoefficient A.toPacketTuple (.mul f g) t.sign
              (castLeaf (PacketLabel.child t.band α a.val) hlast)).value (ordinaryProjection y))
            ((A_base.test i).input z) =
        ∑ u : RawProductIndex (polyRawFamily A.toPacketTuple f)
            (polyRawFamily A.toPacketTuple g) t.sign t.band.succ (Fin.snoc α a.val),
          ((wordSplits uv.2).map fun vw =>
            transitionWeightJet (E_base i) t.sign t.band a.val uv.1 z *
              (complexIndependentJet vw.1
                  (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign (cst u.val.1)).value
                    (ordinaryProjection y)) ((A_base.test i).input z) *
                complexIndependentJet vw.2
                  (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign (cst u.val.2)).value
                    (ordinaryProjection y)) ((A_base.test i).input z))).sum := by
      intro uv _
      rw [polyTerminalCoefficient_mul_jet_eq A.toPacketTuple f g t.sign _ uv.2 hdom,
        Finset.mul_sum]
      have htr := probe_rpi_transport (polyRawFamily A.toPacketTuple f)
        (polyRawFamily A.toPacketTuple g) t.sign t.band.succ (Fin.last m) hd (Fin.snoc α a.val)
        (fun x => transitionWeightJet (E_base i) t.sign t.band a.val uv.1 z *
          ((wordSplits uv.2).map fun vw =>
            complexIndependentJet vw.1
              (fun y => (polyTerminalCoefficient A.toPacketTuple f t.sign x.1).value
                (ordinaryProjection y)) ((A_base.test i).input z) *
            complexIndependentJet vw.2
              (fun y => (polyTerminalCoefficient A.toPacketTuple g t.sign x.2).value
                (ordinaryProjection y)) ((A_base.test i).input z)).sum)
      refine htr.trans ?_
      apply Finset.sum_congr rfl
      intro u _
      rw [← List.sum_map_mul_left]
      rfl
    rw [list_sum_congr _ _ _ hexp, probe_list_finset_sum_comm']
    apply Finset.sum_congr rfl
    intro u _
    have hfib : u.val ∈ rawPrefixProductFiber (polyRawFamily A.toPacketTuple f).tree
        (polyRawFamily A.toPacketTuple g).tree t.sign (by omega) (Fin.snoc α a.val) :=
      (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mp u.property
    have hl : u.val.1 (Fin.last _) + u.val.2 (Fin.last _) = a.val := by
      have h := congrFun hfib.2.2 (Fin.last t.band.val)
      simpa only [Pi.add_apply, Fin.snoc_last] using h
    simp only [value, hl]
  rw [hleft]
  erw [rawProduct_source_children_regroup (polyRawFamily A.toPacketTuple f)
    (polyRawFamily A.toPacketTuple g) t.sign t.band α M value]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hkeep : a.val + c.val ∈ (sourcePrefixTruncation
      (rawProductTree (polyRawFamily A.toPacketTuple f).tree
        (polyRawFamily A.toPacketTuple g).tree) t.sign t.band α M).terms
  · have hkeep' : a.val + c.val ∈ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_pos hkeep, if_pos hkeep']
    simp only [value, Fin.snoc_last]
    rfl
  · have hkeep' : a.val + c.val ∉ (sourcePrefixTruncation
        (polyRawFamily A.toPacketTuple (.mul f g)).tree t.sign t.band α M).terms := hkeep
    rw [if_neg hkeep, if_neg hkeep']

end Hilbert16.PacketCalculus.SourceAlgebra
