import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticCut
import Hilbert16.CleanRoom.AnalyticPrefixJets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InputLabels
import Hilbert16.CleanRoom.PaidSamples
import Hilbert16.CleanRoom.PrefixTransfer
import Hilbert16.CleanRoom.RawFormula
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SampleJets
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.PrefixSupport
/-! # Uniform bounds on the products of the paid Taylor letters -/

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

open Hilbert16.CleanRoom.Refinement Hilbert16.ExponentialMonomial Hilbert16.AnalyticOperations

variable (laws : ∀ i, ComplexDatumLaw (H.cutArgument ok adm i))
  {R : PacketRequest M N K c}
  {t : PacketTest G N c (H.inputPlan ok adm laws R).working}
  (E : PacketEvaluation (H.analyticContext ok adm) t)
  (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
  (fit : H.fitsTerminal ok adm R)
  (same : ∀ i, (args i).lift = E.lift)
  (valid : H.admitsInputs ok adm laws args)

open Hilbert16.AnalyticOperations.ArgumentTaylor

variable {sign : Bool} {j : Fin M} {a : Space j.val} {z : ℂ}
  (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z)
  (w : H.letters ok adm laws sign ⟨j.castSucc,a⟩)

def localLetter (args : ∀ i, PacketEvaluation (H.cutArgument ok adm i) t)
    (paid : Paid (t.weaken (H.inputPlan ok adm laws R).refines) sign ⟨j.castSucc,a⟩ z)
    (w : H.letters ok adm laws sign ⟨j.castSucc,a⟩) (l : Fin w.1.val.length) :=
  (H.letter_paid ok adm laws paid w l).bandGerm (args (w.2.val l))

theorem localLetter_jet (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    (l : Fin w.1.val.length) (u : List (ComplexDerivativeSlot (N+K))) :
    complexIndependentJet u (H.localLetter ok adm laws args paid w l) (t.input z) =
      ((args (w.2.val l)).raw sign
        ⟨j.castSucc,exponentCoordinates j.val (w.1.val.get l)⟩).jet u z :=
  (H.letter_paid ok adm laws paid w l).bandGerm_jet (args (w.2.val l)) (cover (w.2.val l)) u

theorem localLetter_room :
    ∃ V : Set (ComplexSpace (N+K)), IsOpen V ∧ t.input z ∈ V ∧
      ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H.localLetter ok adm laws args paid w l) V := by
  choose V op mem sm using fun l =>
    (H.letter_paid ok adm laws paid w l).bandGerm_room (args (w.2.val l))
  exact ⟨⋂ l, V l,isOpen_iInter_of_finite op,mem_iInter.mpr mem,
    fun l => (sm l).mono (iInter_subset V l)⟩

/-- Each differentiated letter reads the requested word on
the actual source evaluation. All product splittings stay in
that finite order and retain the same marks.
Source: `04-calculus.tex:245–285,623–652`. -/
theorem localLetter_product (cover : ∀ i, t.CoverAt (args i).domain (args i).backgroundRawDomain z)
    {r : ℕ} {L : ℝ} (large : 1 ≤ L)
    (bound : ∀ (l : Fin w.1.val.length) (u : List (ComplexDerivativeSlot (N+K))), u.length ≤ r →
      ‖((args (w.2.val l)).raw sign
        ⟨j.castSucc,exponentCoordinates j.val (w.1.val.get l)⟩).jet u z‖ ≤ L)
    (v : List (ComplexDerivativeSlot (N+K))) (size : v.length ≤ r) :
    ‖complexIndependentJet v (fun y => ∏ l, H.localLetter ok adm laws args paid w l y)
      (t.input z)‖ ≤ ((2 : ℝ)^r * L) ^ w.1.val.length := by
  obtain ⟨V,op,inside,smooth⟩ := H.localLetter_room ok adm laws args paid w
  have B := norm_independentJet_finprod_uniform Finset.univ
    (H.localLetter ok adm laws args paid w) op (fun l _ => smooth l) (r := r) large inside
    (fun l _ u hu => by rw [H.localLetter_jet ok adm laws args paid w cover]; exact bound l u hu) v size
  simpa only [Finset.card_univ,Fintype.card_fin] using B

#print axioms localLetter_room
#print axioms localLetter_jet
#print axioms localLetter_product

end Hilbert16.CleanRoom.RawStack
