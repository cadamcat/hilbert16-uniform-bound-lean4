import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Independent mixed-kernel coordinates

The undamped mixed kernel takes its six independent blocks
(length, slope, left amplitudes, right amplitudes, input state,
ordinary parameters) from one finite-dimensional space. The block-split
equivalence below is the layout for every mixed certificate built here.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- A finite-dimensional space splits into two consecutive blocks. -/
def blockSplit (m n : ℕ) : Space (m + n) ≃L[ℝ] (Space m × Space n) where
  toFun := fun x => (fun i => x (Fin.castAdd n i), fun i => x (Fin.natAdd m i))
  invFun := fun p => Fin.append p.1 p.2
  left_inv := by
    intro x
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
      simp only [Fin.append_left, Fin.append_right]
  right_inv := by
    rintro ⟨y, z⟩
    exact Prod.ext (funext fun i => Fin.append_left y z i)
      (funext fun i => Fin.append_right y z i)
  map_add' := by
    intro x y
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> rfl
  map_smul' := by
    intro c x
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> rfl

/-- A one-dimensional space is the scalar field. -/
def spaceOne : Space 1 ≃L[ℝ] ℝ where
  toFun := fun x => x 0
  invFun := fun a _ => a
  left_inv := by
    intro x
    ext i
    fin_cases i
    rfl
  right_inv := by
    intro a
    rfl
  map_add' := by
    intros
    rfl
  map_smul' := by
    intros
    rfl

/-- The trailing blocks: right amplitudes, input state, ordinary parameters. -/
def mixedLength (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : ℝ :=
  spaceOne ((blockSplit 1 _ x).1)

def mixedSlope (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit 1 _ x).2).1)

def mixedLeft (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : Space e :=
  (blockSplit e _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).1

def mixedRight (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : Space h :=
  (blockSplit h _ (blockSplit e _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).1

def mixedInput (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : ℝ :=
  spaceOne ((blockSplit 1 _
    (blockSplit h _ (blockSplit e _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).1)

def mixedParam (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) : Space p :=
  (blockSplit 1 _
    (blockSplit h _ (blockSplit e _ (blockSplit 1 _ (blockSplit 1 _ x).2).2).2).2).2

/-- Every projection is continuous, as a composition of continuous linear maps. -/
theorem mixedLength_cont (e h p : ℕ) : Continuous (mixedLength e h p) := by
  unfold mixedLength
  continuity

theorem mixedSlope_cont (e h p : ℕ) : Continuous (mixedSlope e h p) := by
  unfold mixedSlope
  continuity

theorem mixedLeft_cont (e h p : ℕ) : Continuous (mixedLeft e h p) := by
  unfold mixedLeft
  continuity

theorem mixedRight_cont (e h p : ℕ) : Continuous (mixedRight e h p) := by
  unfold mixedRight
  continuity

theorem mixedInput_cont (e h p : ℕ) : Continuous (mixedInput e h p) := by
  unfold mixedInput
  continuity

theorem mixedParam_cont (e h p : ℕ) : Continuous (mixedParam e h p) := by
  unfold mixedParam
  continuity

#print axioms blockSplit
#print axioms spaceOne
#print axioms mixedLength_cont
#print axioms mixedSlope_cont
#print axioms mixedParam_cont

end Hilbert16.TerminalAnnuli
