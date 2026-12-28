import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
/-!
# Independent one-rate kernel coordinates

The one-rate layer kernel takes its five independent blocks (rate, left
amplitudes, right amplitudes, input state, ordinary parameters) from one
finite-dimensional space. The projections are fixed ambient coordinates and
assemble into the layout equivalence of every layer certificate built here.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

def layerRate (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) : ℝ :=
  spaceOne ((blockSplit 1 _ x).1)

def layerLeft (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) : Space e :=
  (blockSplit e _ (blockSplit 1 _ x).2).1

def layerRight (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) : Space h :=
  (blockSplit h _ (blockSplit e _ (blockSplit 1 _ x).2).2).1

def layerInput (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) : ℝ :=
  spaceOne ((blockSplit 1 _ (blockSplit h _ (blockSplit e _ (blockSplit 1 _ x).2).2).2).1)

def layerParam (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) : Space p :=
  (blockSplit 1 _ (blockSplit h _ (blockSplit e _ (blockSplit 1 _ x).2).2).2).2

theorem layerRate_cont (e h p : ℕ) : Continuous (layerRate e h p) := by
  unfold layerRate; continuity

theorem layerLeft_cont (e h p : ℕ) : Continuous (layerLeft e h p) := by
  unfold layerLeft; continuity

theorem layerRight_cont (e h p : ℕ) : Continuous (layerRight e h p) := by
  unfold layerRight; continuity

theorem layerInput_cont (e h p : ℕ) : Continuous (layerInput e h p) := by
  unfold layerInput; continuity

theorem layerParam_cont (e h p : ℕ) : Continuous (layerParam e h p) := by
  unfold layerParam; continuity

/-- The layer layout equivalence (plain linear form). -/
def layerEquivLin (e h p : ℕ) :
    Space (1 + (e + (h + (1 + p)))) ≃ₗ[ℝ] LayerArguments e h p where
  toFun x := (layerRate e h p x, layerLeft e h p x, layerRight e h p x,
    layerInput e h p x, layerParam e h p x)
  invFun v := Fin.append (spaceOne.symm v.1)
    (Fin.append v.2.1 (Fin.append v.2.2.1 (Fin.append (spaceOne.symm v.2.2.2.1) v.2.2.2.2)))
  left_inv := by
    intro x
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have hi : i = 0 := Subsingleton.elim _ _
      simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
        Fin.append_left, Fin.append_right, hi]
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
          Fin.append_left, Fin.append_right]
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
            Fin.append_left, Fin.append_right]
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
          · have hi : i = 0 := Subsingleton.elim _ _
            simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
              Fin.append_left, Fin.append_right, hi]
          · simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
              Fin.append_left, Fin.append_right]
  right_inv := by
    rintro ⟨q, E, D, z, η⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    all_goals simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
      Fin.append_left, Fin.append_right, LinearEquiv.apply_symm_apply]
  map_add' := by
    intro x y
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    all_goals simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
      blockSplit_fst_add, blockSplit_snd_add, map_add]
  map_smul' := by
    intro c x
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    all_goals simp [layerRate, layerLeft, layerRight, layerInput, layerParam,
      blockSplit_fst_smul, blockSplit_snd_smul, map_smul]

/-- The layer layout as a continuous equivalence. -/
def layerEquiv (e h p : ℕ) : Space (1 + (e + (h + (1 + p)))) ≃L[ℝ] LayerArguments e h p :=
  (layerEquivLin e h p).toContinuousLinearEquiv

theorem layerEquiv_apply (e h p : ℕ) (x : Space (1 + (e + (h + (1 + p))))) :
    layerEquiv e h p x = (layerRate e h p x, layerLeft e h p x, layerRight e h p x,
      layerInput e h p x, layerParam e h p x) := rfl

theorem layerRate_analytic (e h p : ℕ) : AnalyticOnNhd ℝ (layerRate e h p) univ := by
  have heq : layerRate e h p = fun x : Space (1 + (e + (h + (1 + p)))) =>
    x (Fin.castAdd (e + (h + (1 + p))) (0 : Fin 1)) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (e + (h + (1 + p)))) →L[ℝ] ℝ).analyticOnNhd univ

theorem layerLeft_coord_analytic (e h p : ℕ) (j : Fin e) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (e + (h + (1 + p)))) => layerLeft e h p x j) univ := by
  have heq : (fun x : Space (1 + (e + (h + (1 + p)))) => layerLeft e h p x j) =
    fun x => x (Fin.natAdd 1 (Fin.castAdd (h + (1 + p)) j)) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (e + (h + (1 + p)))) →L[ℝ] ℝ).analyticOnNhd univ

theorem layerRight_coord_analytic (e h p : ℕ) (j : Fin h) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (e + (h + (1 + p)))) => layerRight e h p x j) univ := by
  have heq : (fun x : Space (1 + (e + (h + (1 + p)))) => layerRight e h p x j) =
    fun x => x (Fin.natAdd 1 (Fin.natAdd e (Fin.castAdd (1 + p) j))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (e + (h + (1 + p)))) →L[ℝ] ℝ).analyticOnNhd univ

theorem layerInput_analytic (e h p : ℕ) : AnalyticOnNhd ℝ (layerInput e h p) univ := by
  have heq : layerInput e h p = fun x : Space (1 + (e + (h + (1 + p)))) =>
    x (Fin.natAdd 1 (Fin.natAdd e (Fin.natAdd h (Fin.castAdd p (0 : Fin 1))))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (e + (h + (1 + p)))) →L[ℝ] ℝ).analyticOnNhd univ

theorem layerParam_coord_analytic (e h p : ℕ) (k : Fin p) :
    AnalyticOnNhd ℝ (fun x : Space (1 + (e + (h + (1 + p)))) => layerParam e h p x k) univ := by
  have heq : (fun x : Space (1 + (e + (h + (1 + p)))) => layerParam e h p x k) =
    fun x => x (Fin.natAdd 1 (Fin.natAdd e (Fin.natAdd h (Fin.natAdd 1 k)))) := rfl
  rw [heq]
  exact ((ContinuousLinearMap.proj _) : Space (1 + (e + (h + (1 + p)))) →L[ℝ] ℝ).analyticOnNhd univ

#print axioms layerEquiv
#print axioms layerRate_analytic
#print axioms layerParam_coord_analytic

end Hilbert16.TerminalAnnuli
