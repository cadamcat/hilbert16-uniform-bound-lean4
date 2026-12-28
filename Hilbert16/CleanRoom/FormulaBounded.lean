import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticValues
import Hilbert16.CleanRoom.BoundedSums
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.PreparedStack
import Hilbert16.CleanRoom.ReversePositive
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Real boundedness of a formula with bounded monomials

A well-formed formula whose packet is calculated has values bounded near
the base along the free inputs of the anchors as soon as its monomials do.
Base slots, ordinary coordinates and constants are bounded, sums and
products of bounded values are bounded, jets of positive packets are
bounded, and an admissible analytic operation is bounded by the
convergence of its arguments. By the real-bound criterion every calculated
packet of the formula is then positive.
Source: `04-calculus.tex:197–209,561–615,623–652`, `05-elimination.tex:254–262,319–328`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

namespace PacketFormula

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

/-- The separate success claim for the arguments of a computed analytic call. -/
def AnalyticArgumentsCalculateSeparately {s : ℕ} {G' : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {fs : Fin s → PacketFormula (d + 1) N M K}
    (_ : ((PacketFormula.analytic s G' U fs).interpret Y B).isSome) : Prop :=
  ∀ i, ((fs i).interpret Y B).isSome

theorem isSome_deriv {j : Fin N} {f : PacketFormula (d + 1) N M K}
    (h : ((PacketFormula.deriv j f).interpret Y B).isSome) : (f.interpret Y B).isSome := by
  obtain ⟨out, receipt⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨read, done, _⟩ := Option.map_eq_some_iff.mp receipt
  rw [interpretOn] at done
  obtain ⟨arg, computed, _⟩ := from_bind done
  unfold interpret
  rw [computed]
  rfl

theorem isSome_freeDeriv {j : Fin K} {f : PacketFormula (d + 1) N M K}
    (h : ((PacketFormula.freeDeriv j f).interpret Y B).isSome) : (f.interpret Y B).isSome := by
  obtain ⟨out, receipt⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨read, done, _⟩ := Option.map_eq_some_iff.mp receipt
  rw [interpretOn] at done
  obtain ⟨arg, computed, _⟩ := from_bind done
  unfold interpret
  rw [computed]
  rfl

end PacketFormula

namespace StageHistory

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

open PacketFormula (CurrentState)
open private PacketFormula.operation_done from Hilbert16.CleanRoom.PacketFormula

private theorem currentBound (past : (CurrentState.initial Y B).Change)
    {Q : RealPacketField Tag G N c} {v : Space (N + K) → ℝ} {spec : PacketCore Tag G N c → Prop}
    (done : Calculation.Done past.next.cores past.next.regime v spec Q.core)
    (actual : EqOn Q.value v Q.core.realDomain) (positive : Q.Positive) :
    PacketFormula.BoundedNear B.point c v :=
  boundedNear_of_restriction (packetRestriction_comp past.context done.1) actual done.complex positive

include H in
private theorem formula_bounded_on : ∀ (f : PacketFormula (d + 1) N M K),
    (∀ γ ∈ f.Monomials, PacketFormula.BoundedNear B.point c
      (fun x => Real.exp (-(∑ i, γ i * (Y 0).scale x i)))) →
    ∀ (past : (CurrentState.initial Y B).Change) {out : past.next.Execution},
      PacketFormula.interpretOn Y f past.next = some out →
      PacketFormula.BoundedNear B.point c (f.value Y) ∧ (out.result past.next).Positive := by
  intro f
  induction f with
  | base i =>
    intro _ past out ok
    have bound := H.jet_bounded (.base i) rfl (H.positive i) []
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | ordinary j =>
    intro _ past out ok
    have bound : PacketFormula.BoundedNear B.point c (PacketFormula.value Y (.ordinary j)) :=
      PacketFormula.bounded_ordinary (v := fun t => t j) (continuous_apply j).continuousAt _
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | const a =>
    intro _ past out ok
    have bound : PacketFormula.BoundedNear B.point c (PacketFormula.value Y (.const a)) :=
      PacketFormula.bounded_ordinary (v := fun _ => a) continuousAt_const _
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | monomial γ =>
    intro monos past out ok
    have bound : PacketFormula.BoundedNear B.point c (PacketFormula.value Y (.monomial γ)) :=
      monos γ (by simp [PacketFormula.Monomials])
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | add f g ihf ihg =>
    intro monos past out ok
    obtain ⟨left, right, hLeft, hRight, _⟩ := PacketFormula.add_read Y ok
    have bf := (ihf (fun γ hγ => monos γ (Or.inl hγ)) past hLeft).1
    have bg := (ihg (fun γ hγ => monos γ (Or.inr hγ))
      (CurrentState.Change.thenChange _ past left.change) hRight).1
    have bound : PacketFormula.BoundedNear B.point c (PacketFormula.value Y (.add f g)) := bf.add bg
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | mul f g ihf ihg =>
    intro monos past out ok
    obtain ⟨left, right, hLeft, hRight, _⟩ := PacketFormula.mul_read Y ok
    have bf := (ihf (fun γ hγ => monos γ (Or.inl hγ)) past hLeft).1
    have bg := (ihg (fun γ hγ => monos γ (Or.inr hγ))
      (CurrentState.Change.thenChange _ past left.change) hRight).1
    have bound : PacketFormula.BoundedNear B.point c (PacketFormula.value Y (.mul f g)) := bf.mul bg
    exact ⟨bound, PacketFormula.positive_on Y H.positive past ok bound⟩
  | deriv j f ih | freeDeriv j f ih =>
    intro monos past out ok
    rw [PacketFormula.interpretOn] at ok
    obtain ⟨arg, hArg, finish⟩ := PacketFormula.from_bind ok
    obtain ⟨last, hLast, final⟩ := PacketFormula.from_bind finish
    cases Option.some.inj final
    obtain ⟨Q, done, rfl, actual⟩ := PacketFormula.operation_done hLast
    obtain ⟨law, eq⟩ := done.2.2.2.2
    have positive : done.field.Positive := by
      change Q.tree.array.IsPositive
      rw [eq]
      exact (Calculation.selectedDerivative _ law _).positive (ih monos past hArg).2
    refine ⟨currentBound (CurrentState.Change.thenChange _ past arg.change) (Q := done.field) done actual positive, ?_⟩
    change ((arg.change.next.append Q done).result arg.change.next).Positive
    rwa [CurrentState.append_result]
  | analytic s G' U fs _ =>
    intro _ past out ok
    rw [PacketFormula.interpretOn] at ok
    obtain ⟨args, _, finish⟩ := PacketFormula.from_bind ok
    obtain ⟨last, hLast, final⟩ := PacketFormula.from_bind finish
    cases Option.some.inj final
    obtain ⟨Q, done, rfl, actual⟩ := PacketFormula.operation_done hLast
    obtain ⟨_,_,_,_,_,_,_,_,_,positive,_⟩ := done.2.2.2.2
    refine ⟨currentBound (CurrentState.Change.thenChange _ past args.change) (Q := done.field) done actual positive, ?_⟩
    change ((args.change.next.append Q done).result args.change.next).Positive
    rwa [CurrentState.append_result]

/-- A well-formed formula with a calculated packet and bounded monomials is
bounded near the base, and its packet is positive. -/
theorem formula_bounded (f : PacketFormula (d + 1) N M K)
    (_ : Stage.wellFormed Y B f) (ok : (H.packet f).isSome)
    (monos : ∀ γ ∈ f.Monomials, PacketFormula.BoundedNear B.point c
      (fun x => Real.exp (-(∑ i, γ i * (Y 0).scale x i)))) :
    PacketFormula.BoundedNear B.point c (H.value f) ∧ ((H.packet f).get ok).Positive := by
  have computed : PacketFormula.interpret Y B f = some ((H.packet f).get ok) := (Option.some_get ok).symm
  obtain ⟨out, step, read⟩ := Option.map_eq_some_iff.mp computed
  rw [← read]
  exact H.formula_bounded_on f monos (CurrentState.Change.same _) step

end StageHistory

#print axioms StageHistory.formula_bounded

end Hilbert16.CleanRoom
