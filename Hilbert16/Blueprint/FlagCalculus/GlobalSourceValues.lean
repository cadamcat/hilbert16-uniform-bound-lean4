import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Glued original source values with a single determination -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} [Subsingleton Tag] {d : ℕ}

/-- The original ambient values glue on the union of their representative
domains when the primitive determination is unique. Outside that union the
value is extended by zero. Source: 04-calculus.tex:90–100. -/
def LiftedFunction.globalSourceValue (g : LiftedFunction Tag d) (x : ComplexSpace d) : ℂ := by
  classical
  exact if h : ∃ r, x ∈ g.domain r then g.value h.choose x else 0

/-- The glued value is the original function on every actual representative
domain; no source evaluation or formal identity is assumed. -/
theorem LiftedFunction.globalSourceValue_actual (g : LiftedFunction Tag d)
    (r : g.Representative) {x : ComplexSpace d} (hx : x ∈ g.domain r) :
    g.globalSourceValue x = g.value r x := by
  classical
  let h : ∃ r, x ∈ g.domain r := ⟨r, hx⟩
  unfold LiftedFunction.globalSourceValue
  rw [dite_eq_left h]
  exact g.overlap _ r (Subsingleton.elim _ _) ⟨h.choose_spec, hx⟩

/-- Global actual source coverage identifies the glued function with its
literal original formula, on the entire independent ambient space. -/
theorem LiftedFunction.globalSourceValue_eq (g : LiftedFunction Tag d)
    (f : ComplexSpace d → ℂ)
    (coverage : ∀ x, ∃ r, x ∈ g.domain r)
    (actual : ∀ r x, x ∈ g.domain r → g.value r x = f x) :
    g.globalSourceValue = f := by
  funext x
  obtain ⟨r, hr⟩ := coverage x
  exact (g.globalSourceValue_actual r hr).trans (actual r x hr)

/-- Each fixed packet atom keeps its original ambient formula and all
its representative domains under the single source determination. -/
def packetSourceValues {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (a : PacketAtom C) : ComplexSpace (n + k) → ℂ :=
  a.function.globalSourceValue

theorem packetSourceValues_actual {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (a : PacketAtom C) (r : a.function.Representative)
    {x : ComplexSpace (n + k)} (hx : x ∈ a.function.domain r) :
    a.function.value r x = packetSourceValues C a x :=
  (a.function.globalSourceValue_actual r hx).symm

#print axioms LiftedFunction.globalSourceValue
#print axioms LiftedFunction.globalSourceValue_actual
#print axioms LiftedFunction.globalSourceValue_eq
#print axioms packetSourceValues_actual

end Hilbert16.Blueprint
