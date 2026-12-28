import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
/-! # Exact cancellation in finite local representative formulas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem threeAtomZeroFormulaEvaluation {Tag : Type} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation C T) (f : PacketFormula C) (D : Set ℂ)
    (p l c : PacketAtom C)
    (hpd : D ⊆ p.domain Ev) (hld : D ⊆ l.domain Ev) (hcd : D ⊆ c.domain Ev)
    (hAtoms : ∀ a ∈ f.atoms, a = p ∨ a = l ∨ a = c)
    (v : ∀ (rp : p.function.Representative) (rl : l.function.Representative)
      (rc : c.function.Representative), PacketAtom C → ComplexSpace (n + k) → ℂ)
    (vp : ∀ rp rl rc x, v rp rl rc p x = p.function.value rp x)
    (vl : ∀ rp rl rc x, v rp rl rc l x = l.function.value rl x)
    (vc : ∀ rp rl rc x, v rp rl rc c x = c.function.value rc x)
    (hregular : ∀ rp rl rc x, f.RegularAt (v rp rl rc) x)
    (hzero : ∀ rp rl rc, f.eval (v rp rl rc) = 0) :
    ∃ V : FormulaEvaluation Ev f D, ∀ w z, V.jet w z = 0 := by
  classical
  refine ⟨{
    atom_domains := ?_
    jet := fun _ _ => 0
    local_formula := ?_ }, ?_⟩
  · intro a ha z hz
    rcases hAtoms a ha with hp | hl | hc
    · subst a
      exact hpd hz
    · subst a
      exact hld hz
    · subst a
      exact hcd hz
  · intro z hz
    obtain ⟨Wp, rp, hWp, hzp, htagp, hprepp⟩ :=
      (p.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hpd hz)
    obtain ⟨Wl, rl, hWl, hzl, htagl, hprepl⟩ :=
      (l.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hld hz)
    obtain ⟨Wc, rc, hWc, hzc, htagc, hprepc⟩ :=
      (c.evaluation Ev).locally_represented z
        (by simpa only [PacketAtom.domain, PacketAtom.evaluation] using hcd hz)
    let W := p.function.domain rp ∩ (l.function.domain rl ∩ c.function.domain rc)
    let values := v rp rl rc
    refine ⟨W, values, (p.function.domain_open rp).inter
      ((l.function.domain_open rl).inter (c.function.domain_open rc)), ?_, ?_, ?_, ?_⟩
    · exact ⟨(hprepp z ⟨hzp, hpd hz⟩).1,
        ⟨(hprepl z ⟨hzl, hld hz⟩).1, (hprepc z ⟨hzc, hcd hz⟩).1⟩⟩
    · intro a ha
      rcases hAtoms a ha with hp | hl | hc
      · subst a
        refine ⟨rp, htagp, ?_, ?_⟩
        · intro x hx
          exact hx.1
        · intro x hx
          exact vp rp rl rc x
      · subst a
        refine ⟨rl, htagl, ?_, ?_⟩
        · intro x hx
          exact hx.2.1
        · intro x hx
          exact vl rp rl rc x
      · subst a
        refine ⟨rc, htagc, ?_, ?_⟩
        · intro x hx
          exact hx.2.2
        · intro x hx
          exact vc rp rl rc x
    · intro x hx
      exact hregular rp rl rc x
    · intro w
      have hf : f.eval values = 0 := hzero rp rl rc
      rw [hf]
      exact (congrFun (complexIndependentJet_zero w) (T.input z)).symm
  · intro w z
    rfl

end Hilbert16.TerminalAtlas.InitialChartData
