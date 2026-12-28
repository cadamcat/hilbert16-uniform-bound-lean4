import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticRaw
import Hilbert16.CleanRoom.AnalyticRequests
import Hilbert16.CleanRoom.AnalyticSource
import Hilbert16.CleanRoom.AnalyticTerminal
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.InputPoint
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleDomain
import Hilbert16.CleanRoom.StageArray
import Hilbert16.CleanRoom.Store
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
/-! # The common analytic determination on each requested sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RawStack

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d s : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} (H : RawStack source Y B)
  {fs : Fin s → PacketFormula (d+1) N M K} {f : ComplexSpace s → ℂ}
  {U : Set (ComplexSpace s)}
  (ok : ∀ i, (H.packet (fs i)).isSome) (adm : Stage.wellFormed Y B (.analytic s f U fs))

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)

/-- Retain all the background and logarithm determinations
of the context. Cutoffs are indexed by their actual origin.
Source: `04-calculus.tex:95–127,223–241,623–652`. -/
def analyticFlag : PacketFlagEvaluation (H.analyticSource ok adm laws) t where
  lift := E.lift
  root_lifts := E.root_lifts
  background := E.background
  logarithm := E.logarithm
  background_lift := E.background_lift
  logarithm_lift := E.logarithm_lift
  background_identity := E.background_identity
  logarithm_identity := E.logarithm_identity
  cutoffDomain := Sum.elim E.cutoffDomain (fun a => (args a.1).cutoffDomain a.2)
  cutoff := Sum.rec (fun a => E.cutoff a) (fun a => (args a.1).cutoff a.2)

/-- The terminal and nonterminal bands read their own marks,
even if the terminal label is evaluated by an earlier owner. -/
def analyticMark (sign : Bool) (α : PacketLabel M) : Tag :=
  Fin.lastCases (E.terminalLift sign) (E.lift sign) α.1

theorem analyticMark_band (sign : Bool) (j : Fin M) (a : Space j.val) :
    H.analyticMark ok adm laws E sign ⟨j.castSucc,a⟩ = E.lift sign j := by
  simp [analyticMark]

theorem analyticMark_terminal (sign : Bool) (ν : Space M) :
    H.analyticMark ok adm laws E sign (PacketLabel.leaf M ν) = E.terminalLift sign := by
  simp [analyticMark,PacketLabel.leaf]

/-- Only main domain uses can require a terminal ordinary
representative. The room for such a use is read from the
calculated coefficient of that particular label. -/
def fitsTerminal (R : PacketRequest M N K c) : Prop :=
  ∀ u ∈ R.domainUses, u.backgroundNode = none →
    R.ordinary.larger ⊆ H.terminalRoom ok adm (u.sign,u.label)

theorem terminal_room {D : PacketTest G N c R}
    (fit : H.fitsTerminal ok adm R)
    {sign : Bool} (ν : Space M) {z : ℂ} (use : Paid D sign (PacketLabel.leaf M ν) z) :
    D.ordinary.value z ∈ (H.terminalCoefficient ok adm sign ν).domain := by
  have ordinary := use.ordinary
  rcases use with ⟨_,j,hj,_⟩ | ⟨u,hu,main,hs,hl,_⟩
  · have eq : M = j.val := congrArg Fin.val hj
    omega
  · have room := fit u hu main
    rw [hs,hl] at room
    have inside := room ordinary
    have last : (PacketLabel.leaf M ν).1 = Fin.last M := rfl
    simp only [terminalRoom,dite_eq_left last] at inside
    exact inside

/-- Admission is read at the covered inputs of the prepared request.
Source: 04-calculus.tex:46–77,95–158,623–652. -/
def admitsInputs : Prop :=
  ∀ sign (j : Fin M) (a : Space j.val) (z : ℂ),
    Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z →
    (∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) →
      (fun i => ((args i).raw sign ⟨j.castSucc,0⟩).jet [] z) ∈ U

/-- On every paid sample use the open domain of actual local
representatives. The terminal case follows from the ordinary
room fit, the shorter cases from the prepared input list.
Source: `04-calculus.tex:95–109,128–134,623–652`. -/
theorem analytic_domain_paid
    (fit : H.fitsTerminal ok adm R)
    (same : ∀ i, (args i).lift = E.lift)
    (valid : H.admitsInputs ok adm laws args) (sign : Bool) (α : PacketLabel M) (z : ℂ)
    (use : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign α z)
    (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z) :
    z ∈ Seed.domain ((H.analyticSource ok adm laws).raw sign α) t.input
      (H.analyticMark ok adm laws E sign α) := by
  apply use.along
  rcases α with ⟨l,a⟩
  induction l using Fin.lastCases with
  | last =>
    change Nonempty (RepresentativeAt
      (H.analyticRaw ok adm laws sign (PacketLabel.leaf M a))
      (H.analyticMark ok adm laws E sign (PacketLabel.leaf M a)) (t.input z))
    rw [H.analyticRaw_leaf,H.analyticMark_terminal]
    refine ⟨⟨E.terminalLift sign,?_,rfl⟩⟩
    have eq : ordinaryProjection (t.input z) = t.ordinary.value z :=
      funext fun i => Fin.append_left (t.ordinary.value z)
        (fun j => Complex.exp (t.path.freeLog z j)) i
    change ordinaryProjection (t.input z) ∈ (H.terminalCoefficient ok adm sign a).domain
    rw [eq]
    exact H.terminal_room ok adm fit a use
  | cast j =>
    rw [H.analyticMark_band]
    exact H.analytic_band_covered ok adm laws sign j a t (H.analyticFlag ok adm laws E args)
      args (fun i => congrFun (congrFun (same i) sign) j) z use cover (valid sign j a z use cover)

#print axioms analyticFlag
#print axioms terminal_room
#print axioms analytic_domain_paid

end Hilbert16.CleanRoom.RawStack
