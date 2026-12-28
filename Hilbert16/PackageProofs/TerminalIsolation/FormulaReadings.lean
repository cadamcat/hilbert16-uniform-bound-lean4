import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.IndependentJets
import Hilbert16.PackageProofs.TerminalIsolation.TerminalEvaluation
/-!
# Exact atom readings of a finite formula evaluation

Source: 03-separation.tex:1065–1116,1226–1238; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem terminalFormula_word_at_atoms {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D : Set ℂ} (S : FormulaEvaluation E f D)
    {z : ℂ} (hz : z ∈ D) (word : List (ComplexDerivativeSlot (n + k))) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet word z = complexIndependentJet word (f.eval v) (T.input z) ∧
        ∀ atom ∈ f.atoms, ∀ w : List (ComplexDerivativeSlot (n + k)),
          complexIndependentJet w (v atom) (T.input z) =
            (atom.evaluation E).jet w z := by
  obtain ⟨W, v, hW, hzW, hatoms, _, hjet⟩ := S.local_formula z hz
  refine ⟨v, hjet word, ?_⟩
  intro atom hatom w
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms atom hatom
  have hin : T.input z ∈ atom.function.domain r := hWdom hzW
  have hD := S.atom_domains atom hatom hz
  obtain ⟨W', r', _, hzW', htag', hrep⟩ :=
    (atom.evaluation E).locally_represented z hD
  obtain ⟨hin', hjets⟩ := hrep z ⟨hzW', hD⟩
  let U := W ∩ atom.function.domain r ∩ atom.function.domain r'
  have hU : IsOpen U := (hW.inter (atom.function.domain_open r)).inter
    (atom.function.domain_open r')
  have hxin : T.input z ∈ U := ⟨⟨hzW, hin⟩, hin'⟩
  have heqU : ∀ x ∈ U, v atom x = atom.function.value r' x := by
    intro x hx
    have hoverlap := atom.function.overlap r r' (htag.trans htag'.symm)
      ⟨hx.1.2, hx.2⟩
    exact (heq hx.1.1).trans hoverlap
  have hjetEq : ∀ w : List (ComplexDerivativeSlot (n + k)),
      Set.EqOn (complexIndependentJet w (v atom))
        (complexIndependentJet w (atom.function.value r')) U := by
    intro w
    induction w with
    | nil => exact heqU
    | cons slot rest ih =>
        intro x hx
        simp only [complexIndependentJet]
        have hrest : Set.EqOn (complexIndependentJet rest (v atom))
            (complexIndependentJet rest (atom.function.value r')) U := by
          intro y hy
          exact ih hy
        have hev := hrest.eventuallyEq_of_mem (hU.mem_nhds hx)
        rw [Filter.EventuallyEq.fderiv_eq hev]
  calc
    complexIndependentJet w (v atom) (T.input z) =
        complexIndependentJet w (atom.function.value r') (T.input z) := hjetEq w hxin
    _ = (atom.evaluation E).jet w z := (hjets w).symm

theorem terminalFormula_readings_overlap {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f g : PacketFormula C} {D₁ D₂ : Set ℂ}
    (S : FormulaEvaluation E f D₁) (Ueval : FormulaEvaluation E g D₂)
    {z : ℂ} (hzS : z ∈ D₁) (hzU : z ∈ D₂) :
    ∃ (vS vU : PacketAtom C → ComplexSpace (n + k) → ℂ)
      (W : Set (ComplexSpace (n + k))),
      IsOpen W ∧ T.input z ∈ W ∧
        (∀ atom, atom ∈ f.atoms → atom ∈ g.atoms →
          Set.EqOn (vS atom) (vU atom) W) ∧
        (∀ word, S.jet word z = complexIndependentJet word (f.eval vS) (T.input z)) ∧
        (∀ word, Ueval.jet word z = complexIndependentJet word (g.eval vU) (T.input z)) := by
  obtain ⟨W₁, vS, hW₁, hx₁, hatoms₁, _, hjet₁⟩ := S.local_formula z hzS
  obtain ⟨W₂, vU, hW₂, hx₂, hatoms₂, _, hjet₂⟩ := Ueval.local_formula z hzU
  let W := W₁ ∩ W₂
  have hW : IsOpen W := hW₁.inter hW₂
  have hxW : T.input z ∈ W := ⟨hx₁, hx₂⟩
  refine ⟨vS, vU, W, hW, hxW, ?_, hjet₁, hjet₂⟩
  intro atom hatom₁ hatom₂ x hx
  obtain ⟨r₁, htag₁, hdom₁, heq₁⟩ := hatoms₁ atom hatom₁
  obtain ⟨r₂, htag₂, hdom₂, heq₂⟩ := hatoms₂ atom hatom₂
  have hoverlap := atom.function.overlap r₁ r₂ (htag₁.trans htag₂.symm)
    ⟨hdom₁ hx.1, hdom₂ hx.2⟩
  calc
    vS atom x = atom.function.value r₁ x := heq₁ hx.1
    _ = atom.function.value r₂ x := hoverlap
    _ = vU atom x := (heq₂ hx.2).symm

end Hilbert16.PackageProofs.TerminalIsolation
