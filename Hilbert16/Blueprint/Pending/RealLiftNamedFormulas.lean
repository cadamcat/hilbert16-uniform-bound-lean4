import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RealLiftFormulaCopies
import Hilbert16.Blueprint.RealLiftReselection
import Hilbert16.Blueprint.RealLiftSourceCopies
import Hilbert16.Blueprint.Systems
/-! # Named finite formulas under real-lift reselection -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A finite sum is a right fold of addition, so reindexing passes through it. -/
private lemma packetFormula_reselectRealLift_sum (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (fs : List (PacketFormula C)) :
    (PacketFormula.sum fs).reselectRealLift C L hL =
      PacketFormula.sum (fs.map fun f => f.reselectRealLift C L hL) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    calc
      (PacketFormula.sum (f :: fs)).reselectRealLift C L hL
          = (PacketFormula.add f (PacketFormula.sum fs)).reselectRealLift C L hL := rfl
      _ = PacketFormula.add (f.reselectRealLift C L hL)
            ((PacketFormula.sum fs).reselectRealLift C L hL) := rfl
      _ = PacketFormula.add (f.reselectRealLift C L hL)
            (PacketFormula.sum (fs.map fun g => g.reselectRealLift C L hL)) := by
          rw [ih]
      _ = PacketFormula.sum ((f :: fs).map fun g => g.reselectRealLift C L hL) := rfl

/-- Subtraction is addition of a constant multiple, so it commutes with reindexing. -/
private lemma packetFormula_reselectRealLift_sub (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f g : PacketFormula C) :
    (f.sub g).reselectRealLift C L hL =
      (f.reselectRealLift C L hL).sub (g.reselectRealLift C L hL) := rfl

/-- Exponentiation is a formula constructor, so it commutes with reindexing. -/
private lemma packetFormula_reselectRealLift_exp (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain)
    (f : PacketFormula C) :
    (PacketFormula.exp f).reselectRealLift C L hL =
      PacketFormula.exp (f.reselectRealLift C L hL) := rfl

/-- Structural reindexing retains each named finite expression. Establish
commutation with the finite sum once, then unfold these four constructors.
No numerical estimate, cutoff or actual representative changes.
Source: 04-calculus.tex:101–109,141–158,280–313. -/
theorem packetFormula_reselect_named (C : PacketCore Tag F n b)
    (L : Space (n + k) → Tag) (hL : Set.EqOn L C.realLift C.realDomain) :
    (∀ sign j ν,
      (PacketFormula.normalization (C := C) sign j ν).reselectRealLift C L hL =
        PacketFormula.normalization (C := C.reselectRealLift L hL) sign j ν) ∧
    (∀ sign j α terms,
      (PacketFormula.transition (C := C) sign j α terms).reselectRealLift C L hL =
        PacketFormula.transition (C := C.reselectRealLift L hL) sign j α terms) ∧
    (∀ l sign j terms,
      (PacketFormula.backgroundTransition (C := C) l sign j terms).reselectRealLift C L hL =
        PacketFormula.backgroundTransition (C := C.reselectRealLift L hL) l sign j terms) ∧
    (∀ l sign j α terms,
      (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).reselectRealLift C L hL =
        PacketFormula.backgroundLabelTransition (C := C.reselectRealLift L hL) l sign j α terms) := by
  refine ⟨fun sign j ν => ?_, fun sign j α terms => ?_, fun l sign j terms => ?_,
    fun l sign j α terms => ?_⟩
  · unfold PacketFormula.normalization
    rw [packetFormula_reselectRealLift_exp, packetFormula_reselectRealLift_sum, List.map_ofFn]
    rfl
  · unfold PacketFormula.transition
    rw [packetFormula_reselectRealLift_sub, packetFormula_reselectRealLift_sum, List.map_map]
    rfl
  · unfold PacketFormula.backgroundTransition
    rw [packetFormula_reselectRealLift_sub, packetFormula_reselectRealLift_sum, List.map_map]
    rfl
  · unfold PacketFormula.backgroundLabelTransition
    rw [packetFormula_reselectRealLift_sub, packetFormula_reselectRealLift_sum, List.map_map]
    rfl

end Hilbert16.Blueprint
