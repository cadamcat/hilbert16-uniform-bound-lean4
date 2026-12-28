import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Restriction of finite polynomial sources to a coupled prefix

Source: 03-separation.tex:132–147,1207–1255; 04-calculus.tex:245–268,280–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The restriction of every actual source of a polynomial prefix is a source
of the restricted output. Product factors restrict coordinate by coordinate
inside the original reachable raw product fiber. -/
theorem polyRawSourcePrefixes_restrict (A : PacketTuple C s) (sign : Bool) (p : PacketPolynomial s)
    {d d' : Fin (m + 1)} (before : d'.val ≤ d.val) {α β : Space d.val}
    (used : β ∈ polyRawSourcePrefixes A sign p d α) :
    (fun i => β (Fin.castLE before i)) ∈
      polyRawSourcePrefixes A sign p d' (fun i => α (Fin.castLE before i)) := by
  classical
  induction p generalizing α β with
  | constant c =>
    change β ∈ ({α} : Finset (Space d.val)) at used
    obtain rfl := Finset.mem_singleton.mp used
    exact Finset.mem_singleton_self _
  | input e =>
    change β ∈ ({α} : Finset (Space d.val)) at used
    obtain rfl := Finset.mem_singleton.mp used
    exact Finset.mem_singleton_self _
  | add f g hf hg =>
    rcases Finset.mem_union.mp used with left | right
    · exact Finset.mem_union_left _ (hf left)
    · exact Finset.mem_union_right _ (hg right)
  | mul f g hf hg =>
    obtain ⟨pair, fiber, selected⟩ := Finset.mem_biUnion.mp used
    let smaller : Space d'.val × Space d'.val :=
      (fun i => pair.1 (Fin.castLE before i), fun i => pair.2 (Fin.castLE before i))
    have full := (finite_rawPrefixProductFiber (polyRawFamily A f).tree
      (polyRawFamily A g).tree sign (Nat.le_of_lt_succ d.isLt) α).mem_toFinset.mp fiber
    have restricted : smaller ∈ rawPrefixProductFiber (polyRawFamily A f).tree
        (polyRawFamily A g).tree sign (Nat.le_of_lt_succ d'.isLt)
          (fun i => α (Fin.castLE before i)) := by
      refine ⟨fun i => full.1 (Fin.castLE before i),
        fun i => full.2.1 (Fin.castLE before i), ?_⟩
      funext i
      exact congrFun full.2.2 (Fin.castLE before i)
    apply Finset.mem_biUnion.mpr
    refine ⟨smaller, (finite_rawPrefixProductFiber _ _ _ _ _).mem_toFinset.mpr restricted, ?_⟩
    rcases Finset.mem_union.mp selected with left | right
    · exact Finset.mem_union_left _ (hf left)
    · exact Finset.mem_union_right _ (hg right)

#print axioms polyRawSourcePrefixes_restrict

end Hilbert16.PacketCalculus
