import Mathlib.Topology.Algebra.Module.FiniteDimension
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-!
# The mixed layout equivalence

The six projections assemble into a linear equivalence with the independent
mixed arguments, with an explicit finite-append inverse. It is built directly
(structure instance with explicit `toFun`/`invFun`); semilinear transitivity
combinators are avoided since their ring-hom implicits do not elaborate here.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

section LayoutEquiv

@[simp] theorem blockSplit_fst (m n : ℕ) (x : Space (m + n)) (i : Fin m) :
    (blockSplit m n x).1 i = x (Fin.castAdd n i) := rfl

@[simp] theorem blockSplit_snd (m n : ℕ) (x : Space (m + n)) (i : Fin n) :
    (blockSplit m n x).2 i = x (Fin.natAdd m i) := rfl

@[simp] theorem blockSplit_fst_eq (m n : ℕ) (x : Space (m + n)) :
    (blockSplit m n x).1 = fun i => x (Fin.castAdd n i) := rfl

@[simp] theorem blockSplit_snd_eq (m n : ℕ) (x : Space (m + n)) :
    (blockSplit m n x).2 = fun i => x (Fin.natAdd m i) := rfl

@[simp] theorem spaceOne_apply (x : Space 1) : spaceOne x = x 0 := rfl

@[simp] theorem spaceOne_symm_apply (a : ℝ) (i : Fin 1) :
    (spaceOne.symm a) i = a := rfl

theorem blockSplit_fst_add (m n : ℕ) (x y : Space (m + n)) :
    (blockSplit m n (x + y)).1 = (blockSplit m n x).1 + (blockSplit m n y).1 :=
  rfl

theorem blockSplit_snd_add (m n : ℕ) (x y : Space (m + n)) :
    (blockSplit m n (x + y)).2 = (blockSplit m n x).2 + (blockSplit m n y).2 :=
  rfl

theorem blockSplit_fst_smul (m n : ℕ) (c : ℝ) (x : Space (m + n)) :
    (blockSplit m n (c • x)).1 = c • (blockSplit m n x).1 :=
  rfl

theorem blockSplit_snd_smul (m n : ℕ) (c : ℝ) (x : Space (m + n)) :
    (blockSplit m n (c • x)).2 = c • (blockSplit m n x).2 :=
  rfl

/-- The mixed layout equivalence (plain linear form). -/
def mixedEquivLin (e h p : ℕ) :
    Space (1 + (1 + (e + (h + (1 + p))))) ≃ₗ[ℝ] MixedArguments e h p where
  toFun x := (mixedLength e h p x, mixedSlope e h p x, mixedLeft e h p x,
    mixedRight e h p x, mixedInput e h p x, mixedParam e h p x)
  invFun v := Fin.append (spaceOne.symm v.1)
    (Fin.append (spaceOne.symm v.2.1)
      (Fin.append v.2.2.1
        (Fin.append v.2.2.2.1
          (Fin.append (spaceOne.symm v.2.2.2.2.1) v.2.2.2.2.2))))
  left_inv := by
    intro x
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
        Fin.append_left, Fin.append_right, hi]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · have hi : i = 0 := Subsingleton.elim _ _
        simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
          Fin.append_left, Fin.append_right, hi]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
            Fin.append_left, Fin.append_right]
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
              Fin.append_left, Fin.append_right]
          · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
            · have hi : i = 0 := Subsingleton.elim _ _
              simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
                Fin.append_left, Fin.append_right, hi]
            · simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput, mixedParam,
                Fin.append_left, Fin.append_right]
  right_inv := by
    rintro ⟨L, W, E, D, z, η⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput,
      mixedParam, Fin.append_left, Fin.append_right,
      LinearEquiv.apply_symm_apply]
  map_add' := by
    intro x y
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput,
      mixedParam, blockSplit_fst_add, blockSplit_snd_add, map_add]
  map_smul' := by
    intro c x
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    all_goals simp [mixedLength, mixedSlope, mixedLeft, mixedRight, mixedInput,
      mixedParam, blockSplit_fst_smul, blockSplit_snd_smul, map_smul]

/-- The mixed layout as a continuous equivalence, for kernel certificates. -/
def mixedEquiv (e h p : ℕ) :
    Space (1 + (1 + (e + (h + (1 + p))))) ≃L[ℝ] MixedArguments e h p :=
  (mixedEquivLin e h p).toContinuousLinearEquiv

/-- The layout computes the projections. -/
theorem mixedEquiv_fst (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).1 = mixedLength e h p x :=
  rfl

theorem mixedEquiv_slope (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).2.1 = mixedSlope e h p x :=
  rfl

theorem mixedEquiv_left (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).2.2.1 = mixedLeft e h p x :=
  rfl

theorem mixedEquiv_right (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).2.2.2.1 = mixedRight e h p x :=
  rfl

theorem mixedEquiv_input (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).2.2.2.2.1 = mixedInput e h p x :=
  rfl

theorem mixedEquiv_param (e h p : ℕ) (x : Space (1 + (1 + (e + (h + (1 + p)))))) :
    (mixedEquiv e h p x).2.2.2.2.2 = mixedParam e h p x :=
  rfl

#print axioms mixedEquivLin
#print axioms mixedEquiv

end LayoutEquiv

end Hilbert16.TerminalAnnuli
