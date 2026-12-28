import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.RestrictedAtlas
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The chosen restricted background atlas

Source: 03-separation.tex:62–76,238–253; 04-calculus.tex:141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The background atlas of node `l` restricted under the prefix `π` of band `p`. -/
def restrictedAtlas (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    PacketAtlas Tag F n b :=
  (restrictedAtlas_exists C l p π).choose

theorem restrictedAtlas_spec (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val) :
    (∀ sign α, UnderPrefix p π α →
      (restrictedAtlas C l p π).raw sign α = (C.backgroundAtlas l).raw sign α) ∧
    (∀ sign α, ¬ UnderPrefix p π α →
      (∀ t : Tag, ∃ r : ((restrictedAtlas C l p π).raw sign α).Representative,
        ((restrictedAtlas C l p π).raw sign α).tag r = t ∧
          ((restrictedAtlas C l p π).raw sign α).domain r = Set.univ) ∧
      ∀ r x, ((restrictedAtlas C l p π).raw sign α).value r x = 0) ∧
    (restrictedAtlas C l p π).tree.children = (C.backgroundAtlas l).tree.children ∧
    ∀ sign ν, ((restrictedAtlas C l p π).tree.array sign).coeff ν =
      if ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩ then
        ((C.backgroundAtlas l).tree.array sign).coeff ν
      else 0 := by
  obtain ⟨under, off, children, array, _⟩ := (restrictedAtlas_exists C l p π).choose_spec
  exact ⟨under, off, children, array⟩

/-- Every representative outside the retained prefix has the full domain.
Source: `03-separation.tex:62–76,238–253`; `04-calculus.tex:141–158`. -/
theorem restrictedAtlas_other_domain (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (sign : Bool) (α : PacketLabel m) (off : ¬ UnderPrefix p π α)
    (r : ((restrictedAtlas C l p π).raw sign α).Representative) :
    ((restrictedAtlas C l p π).raw sign α).domain r = Set.univ :=
  (restrictedAtlas_exists C l p π).choose_spec.2.2.2.2 sign α off r

#print axioms restrictedAtlas_other_domain

end Hilbert16.OwningSymbols
