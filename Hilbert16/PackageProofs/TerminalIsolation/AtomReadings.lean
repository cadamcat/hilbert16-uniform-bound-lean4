import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
/-!
# Smooth local atom representatives and their exact jets

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalReading_contDiffOn {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {r : g.Representative}
    {U : Set (ComplexSpace d)} {v : ComplexSpace d → ℂ}
    (hUsub : U ⊆ g.domain r) (heq : ∀ x ∈ U, v x = g.value r x) :
    ContDiffOn ℝ (⊤ : ℕ∞) v U :=
  (g.smooth r).congr_mono heq hUsub

theorem terminalAtomReading_jet {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {f : PacketFormula C} {D : Set ℂ}
    (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D)
    {W : Set (ComplexSpace (n + k))}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (hW : IsOpen W) (hxW : T.input z ∈ W)
    (hatoms : ∀ a ∈ f.atoms, ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        Set.EqOn (v a) (a.function.value r) W)
    {atom : PacketAtom C} (hatom : atom ∈ f.atoms)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet word (v atom) (T.input z) =
      (atom.evaluation E).jet word z := by
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms atom hatom
  have hin : T.input z ∈ atom.function.domain r := hWdom hxW
  have hD := S.atom_domains atom hatom hz
  obtain ⟨W', r', _, hzW', htag', hrep⟩ :=
    (atom.evaluation E).locally_represented z hD
  obtain ⟨hin', hjets⟩ := hrep z ⟨hzW', hD⟩
  let U := W ∩ atom.function.domain r ∩ atom.function.domain r'
  have hUopen : IsOpen U :=
    (hW.inter (atom.function.domain_open r)).inter (atom.function.domain_open r')
  have hxin : T.input z ∈ U := ⟨⟨hxW, hin⟩, hin'⟩
  have heqU : ∀ x ∈ U, v atom x = atom.function.value r' x := by
    intro x hx
    have hoverlap := atom.function.overlap r r' (htag.trans htag'.symm) ⟨hx.1.2, hx.2⟩
    exact (heq hx.1.1).trans hoverlap
  calc
    complexIndependentJet word (v atom) (T.input z) =
        complexIndependentJet word (atom.function.value r') (T.input z) :=
      terminalIndependentJet_eqOn_open hUopen heqU word hxin
    _ = (atom.evaluation E).jet word z := (hjets word).symm

end Hilbert16.PackageProofs.TerminalIsolation
