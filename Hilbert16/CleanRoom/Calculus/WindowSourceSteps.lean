import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OldTransitions
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.SourceSteps
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPointSteps
import Hilbert16.CleanRoom.Calculus.WindowFringeReads
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.Retest.PrefixSupport
/-! # The old reads of the sources from those of their packets

In the bands a source is read as its packet, so the raw functions which a packet pays are those of the source. A transition of a
packet pays the transition of its source with the same truncation, when the read terms of the source are the kept terms of the
packet. Below the last band the children are those of the packet. At the last band the children of the source are the ordinary
coefficients of the packet, which are read at every determination over the rooms of the coefficients, with the values of the children
of the packet there.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.CleanRoom.Stage
  Hilbert16.CleanRoom.JointGrowth
open Hilbert16.Retest (FlagExponent)
open scoped Topology

section Sources

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  {O : PacketRequest m (n + q) k (Fin.append b u)} {ι : Type} {T : ControlledPacketTests F (Fin.append b u) O ι}

include symbols A₀ in
/-- The transitions of the packets pay the transitions of their sources at some labels of one band, when the read terms of the sources
are the kept terms of the truncations. Below the last band the children are read at the next marks of the packets; at the last band
they are read at every mark, over the rooms of the coefficients of the children below the budget.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/
theorem pointStepsRead_of_paid {point : ι → ℂ} {owner : ι → Bool × Fin m} {mark next : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)}
    {β : ℝ} {d : ℕ} {H : RateThreshold m} {K : ℝ} {Box : Set (ComplexSpace ((n + q) + k))}
    (paid : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A₀ clean sign x.1 j.val →
      ∃ (trim : Bool) (Zt : List (TransitionRequest m)) (next' : ι → Bool → Fin m → Tag),
        (⟨sign, j, prefixOf j.castSucc x.2, β⟩ : TransitionRequest m) ∈ Zt ∧
        (∀ T' : PrefixTruncation (packetAtlas symbols A₀ x.1).tree sign j (prefixOf j.castSucc x.2) β,
          readTerms clean x.1 (prefixOf j.castSucc x.2) T'.terms = keptTerms trim T'.terms) ∧
        StepsPaidAt T point owner mark next' (fun sign j => S.context.logarithm sign j j) (packetAtlas symbols A₀ x.1) trim Zt d H K ∧
        (∀ i, j.val + 1 < m → next' i sign j = next i sign j) ∧
        (j.val + 1 = m → ∀ y ∈ Box, ∀ a ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2), a < max 0 β + 1 →
          ∀ h : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m,
            (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas symbols A₀ x.1) sign (castLeaf _ h))) :
    PointStepsRead symbols A₀ clean T point owner mark next sign j Z β d H K Box := by
  intro i x hx at' hν own z clear high target inBox
  obtain ⟨trim, Zt, next', mem, terms, steps, follows, rooms⟩ := paid x hx at' hν
  obtain ⟨T', small, r, s, f, bound⟩ := steps i _ mem own clear high target
  refine ⟨T', small, ?_⟩
  rw [terms T']
  have parent : (sourceAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩ =
      (packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩ := sourceAtlas_band symbols A₀ x.1 sign j _
  rw [parent]
  by_cases inner : j.val + 1 < m
  · have children : (fun a => (sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a)) =
        fun a => (packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a) :=
      funext fun a => filledRaw_short _ sign _ (by change j.val + 1 ≠ m; omega)
    rw [children, ← follows i inner]
    exact ⟨r, s, f, bound⟩
  · have last : j.val + 1 = m := by omega
    have positive : 0 < m := by omega
    have deep (a : ℝ) : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m := last
    have inTerms (a : keptTerms trim T'.terms) : a.val ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2) := by
      have h := a.property
      unfold keptTerms at h
      split_ifs at h
      · exact ((T'.exact_terms a.val).mp (Finset.mem_filter.mp h).1).1
      · exact ((T'.exact_terms a.val).mp h).1
    have memT (a : keptTerms trim T'.terms) : a.val ∈ T'.terms := by
      have h := a.property
      unfold keptTerms at h
      split_ifs at h
      · exact (Finset.mem_filter.mp h).1
      · exact h
    have each (a : keptTerms trim T'.terms) := filled_deep_germ (packetAtlas symbols A₀ x.1) positive sign _ (deep a.val)
      (t' := next i sign j) (rooms last _ inBox a.val (inTerms a) (small a.val (memT a)) (deep a.val)) (s a)
    let s' (a : keptTerms trim T'.terms) := (each a).choose
    have near : ∀ᶠ y in 𝓝 ((T.test i).input z), ∀ a : keptTerms trim T'.terms,
        ((sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s' a).representative y =
          ((packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s a).representative y :=
      eventually_all.mpr fun a => (each a).choose_spec
    refine ⟨r, s', f, fun w hw => ?_⟩
    have same : (fun y => ((packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩).value r.representative y -
        ∑ a : keptTerms trim T'.terms, Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value f.representative y)) *
          ((sourceAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s' a).representative y) =ᶠ[𝓝 ((T.test i).input z)]
        fun y => ((packetAtlas symbols A₀ x.1).raw sign ⟨j.castSucc, prefixOf j.castSucc x.2⟩).value r.representative y -
          ∑ a : keptTerms trim T'.terms, Complex.exp (-(a.val : ℂ) * Complex.exp ((S.context.logarithm sign j j).value f.representative y)) *
            ((packetAtlas symbols A₀ x.1).raw sign (PacketLabel.child j (prefixOf j.castSucc x.2) a.val)).value (s a).representative y := by
      filter_upwards [near] with y hy
      simp only [hy]
    rw [(complexIndependentJet_eventuallyEq same w).self_of_nhds]
    exact bound w hw

open Classical in
/-- The transitions of the sources at some labels of one band from those of their packets, with the terms trimmed exactly where the
read terms are: at the zero prefix of a positive main scalar, of an equation and of the symbol of the node. Below the last band the
children are read at the next marks of the packets; at the last band they are read at every mark, over the rooms of the coefficients.
Source: `04-calculus.tex:90–109,280–306,356–402,494–537`. -/
theorem pointStepsRead_of_steps {point : ι → ℂ} {owner : ι → Bool × Fin m} {mark next : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Z : Finset (Source m q × FlagExponent m)}
    {β : ℝ} {d : ℕ} {H : RateThreshold m} {K : ℝ} {Box : Set (ComplexSpace ((n + q) + k))}
    (paid : ∀ x ∈ Z, Source.At (j.val + 1) x.1 → x.2 ∈ readLabels symbols A₀ clean sign x.1 j.val →
      ∃ (Zt : List (TransitionRequest m)) (next' : ι → Bool → Fin m → Tag),
        (⟨sign, j, prefixOf j.castSucc x.2, β⟩ : TransitionRequest m) ∈ Zt ∧
        StepsPaidAt T point owner mark next' (fun sign j => S.context.logarithm sign j j) (packetAtlas symbols A₀ x.1)
          (decide (TrimmedAt clean j x.1 (prefixOf j.castSucc x.2))) Zt d H K ∧
        (∀ i, j.val + 1 < m → next' i sign j = next i sign j) ∧
        (j.val + 1 = m → ∀ y ∈ Box, ∀ a ∈ (packetAtlas symbols A₀ x.1).tree.children sign j (prefixOf j.castSucc x.2), a < max 0 β + 1 →
          ∀ h : (PacketLabel.child j (prefixOf j.castSucc x.2) a).1.val = m,
            (fun l => y (Fin.castAdd k l)) ∈ coefficientRoom (packetAtlas symbols A₀ x.1) sign (castLeaf _ h))) :
    PointStepsRead symbols A₀ clean T point owner mark next sign j Z β d H K Box := by
  refine pointStepsRead_of_paid symbols A₀ clean fun x hx at' hν => ?_
  obtain ⟨Zt, next', mem, steps, follows, rooms⟩ := paid x hx at' hν
  have reached : ofPrefix j.castSucc (prefixOf j.castSucc x.2) ∈ sourceLabels clean x.1 := by
    rw [ofPrefix_prefixOf]
    have h : cut j.castSucc.val x.2 = x.2 := hν.1.1
    rw [h]
    exact hν.2
  exact ⟨_, Zt, next', mem, fun T' => readTerms_kept clean reached at' T'.terms, steps, follows, rooms⟩

#print axioms pointStepsRead_of_steps
#print axioms pointStepsRead_of_paid

end Sources

end Hilbert16.CleanRoom.Series
