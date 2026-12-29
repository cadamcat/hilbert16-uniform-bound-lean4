import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.OrdinaryProducers.SectionEval
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftCompare
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthCompare
/-!
# Transition formulas along the ordinary zero section

A prefix truncation of the old tree is already a truncation of the pulled
tree. The transition formula uses only constants, raw atoms, and logarithm
atoms. Reading those atoms on the pulled core leaves the formula unchanged.
An inserted-axis coordinate becomes the constant zero, and an embedded
coordinate or derivative slot is read in the lower space. A derivative along
the inserted axis is sent to the constant zero; the transition formula does
not contain a derivative slot.

The pulled transition is evaluated on the preimage of each old neighborhood.
Its jet is the old jet of the embedded word, and the numerical remainder
bound is the old bound at that word. A controlled family whose ordinary
values lie on the zero section projects to a controlled family of the
pulled-back request, and the uniform transition travels with it.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

open Set Filter
open scoped Topology

theorem formula_sum_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

theorem formula_sum_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x =
      List.sum (fs.map (fun f => f.eval v x)) := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval, List.map_cons,
      List.sum_cons]
    exact congrArg (fun t => f.eval v x + t) (by simpa [PacketFormula.sum] using ih)

/-- Read an old atom value on the zero section. -/
def sectionAtomValue {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ) :
    PacketAtom (pullbackCore C) → ComplexSpace (n + k) → ℂ
  | .raw sign α, y => v (.raw sign α) (complexZeroSection n k y)
  | .backgroundRaw node sign α, y =>
      v (.backgroundRaw node sign α) (complexZeroSection n k y)
  | .background sign band node, y =>
      v (.background sign band node) (complexZeroSection n k y)
  | .logarithm sign band node, y =>
      v (.logarithm sign band node) (complexZeroSection n k y)
  | .cutoff c, y => v (.cutoff c) (complexZeroSection n k y)

@[simp] theorem sectionAtomValue_raw {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (α : PacketLabel m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.raw sign α) y =
      v (PacketAtom.raw sign α) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_backgroundRaw {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (node : Fin m) (sign : Bool) (α : PacketLabel m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.backgroundRaw node sign α) y =
      v (PacketAtom.backgroundRaw node sign α) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_background {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (band node : Fin m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.background sign band node) y =
      v (PacketAtom.background sign band node) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_logarithm {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (sign : Bool) (band node : Fin m) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.logarithm sign band node) y =
      v (PacketAtom.logarithm sign band node) (complexZeroSection n k y) := rfl

@[simp] theorem sectionAtomValue_cutoff {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    (v : PacketAtom C → ComplexSpace ((n + 1) + k) → ℂ)
    (c : C.Cutoff) (y : ComplexSpace (n + k)) :
    sectionAtomValue v (PacketAtom.cutoff c) y =
      v (PacketAtom.cutoff c) (complexZeroSection n k y) := rfl

end Hilbert16.OrdinaryProducers
