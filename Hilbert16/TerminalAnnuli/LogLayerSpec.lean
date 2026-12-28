import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# One-rate logarithmic layer specs

Integer charge weights for the fast layers, the zero base flow and a room
condition make a layer spec of the one-rate logarithmic field. At real block
arguments its field is `D_a p` times the difference of real factor values
at the reassembled profiles and at the profiles with the fast layers removed.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {nL nR ns r k : ℕ}

section Blocks

variable (nL nR ns k)

@[simp] theorem llT_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llT nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = t := by simp [llT]

@[simp] theorem llE_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llE nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = E := by funext i; simp [llE]

@[simp] theorem llH_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llH nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = H := by funext i; simp [llH]

@[simp] theorem llZ_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llZ nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = z := by simp [llZ]

@[simp] theorem llOrd_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llOrd nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = fun i => η (Fin.castSucc (Fin.castAdd ns (Fin.castSucc i))) := by
  funext i; simp [llOrd]

@[simp] theorem llP_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llP nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = η (Fin.castSucc (Fin.castAdd ns (Fin.last k))) := by
  simp [llP]

@[simp] theorem llS_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llS nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = fun i => η (Fin.castSucc (Fin.natAdd (k + 1) i)) := by
  funext i; simp [llS]

@[simp] theorem llW_append (t : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ)
    (η : ComplexSpace (layerParDim k ns)) :
    llW nL nR ns k (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) = η (Fin.last _) := by
  simp only [llW, Fin.append_right]

end Blocks

/-- The layer parameter block of an ordinary block, amplitude, slow amplitudes
and clock ratio. -/
def layerPar (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) : Space (layerParDim k ns) :=
  Fin.snoc (α := fun _ => ℝ) (Fin.append (Fin.snoc (α := fun _ => ℝ) ord p) es) W

@[simp] theorem layerPar_ord (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) (i : Fin k) :
    layerPar ord p es W (Fin.castSucc (Fin.castAdd ns (Fin.castSucc i))) = ord i := by
  simp [layerPar]

@[simp] theorem layerPar_p (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) :
    layerPar ord p es W (Fin.castSucc (Fin.castAdd ns (Fin.last k))) = p := by
  simp [layerPar]

@[simp] theorem layerPar_s (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) (i : Fin ns) :
    layerPar ord p es W (Fin.castSucc (Fin.natAdd (k + 1) i)) = es i := by
  simp only [layerPar, Fin.snoc_castSucc, Fin.append_right]

@[simp] theorem layerPar_W (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) :
    layerPar ord p es W (Fin.last _) = W := by
  simp [layerPar]

/-- Real reassembled profiles. -/
def llProfilesR (I : LogLayerIdx nL nR ns r) (t : ℝ) (E : Space nL) (H : Space nR) (z W : ℝ)
    (es : Space ns) : Space r := fun j =>
  match I.τ.symm j with
  | .inl i => E i * Real.exp ((I.β j : ℝ) * ((I.κ : ℝ) * W * t + z))
  | .inr (.inl i) => H i * Real.exp ((I.β j : ℝ) * (-((I.κ : ℝ) * W * (1 - t)) + z))
  | .inr (.inr s) => es s * Real.exp ((I.β j : ℝ) * ((I.κ : ℝ) * W * t + z))

/-- Real reassembled profiles without fast layers. -/
def llProfilesR0 (I : LogLayerIdx nL nR ns r) (t : ℝ) (z W : ℝ) (es : Space ns) : Space r := fun j =>
  match I.τ.symm j with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr s) => es s * Real.exp ((I.β j : ℝ) * ((I.κ : ℝ) * W * t + z))

theorem complexify_layerArgs (t : ℝ) (E : Space nL) (H : Space nR) (z : ℝ)
    (η : Space (layerParDim k ns)) :
    complexify (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) η) =
      Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => (t : ℂ)) (complexify E))
        (complexify H)) (fun _ : Fin 1 => (z : ℂ))) (complexify η) := by
  rw [complexify_append, complexify_append, complexify_append, complexify_append]
  rfl

theorem complexify_llArgs (I : LogLayerIdx nL nR ns r) (t : ℝ) (E : Space nL) (H : Space nR)
    (z : ℝ) (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) :
    llArgs I (complexify (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) (layerPar ord p es W))) =
      complexify (Fin.append (Fin.append ord (llProfilesR I t E H z W es)) (fun _ : Fin 1 => (0 : ℝ))) := by
  rw [complexify_layerArgs]
  unfold llArgs
  rw [complexify_append, complexify_append]
  have hW : complexify (layerPar ord p es W) (Fin.last _) = (W : ℂ) := by
    show ((layerPar ord p es W (Fin.last _) : ℝ) : ℂ) = _; rw [layerPar_W]
  have hS : ∀ i, complexify (layerPar ord p es W) (Fin.castSucc (Fin.natAdd (k + 1) i)) = (es i : ℂ) := by
    intro i; show ((layerPar ord p es W _ : ℝ) : ℂ) = _; rw [layerPar_s]
  congr 2
  · rw [llOrd_append]
    funext i
    show ((layerPar ord p es W _ : ℝ) : ℂ) = _
    rw [layerPar_ord]; rfl
  · funext j
    show _ = ((llProfilesR I t E H z W es j : ℝ) : ℂ)
    rcases h : I.τ.symm j with i | i | s
    · simp only [llProfiles, llProfilesR, h]
      rw [llE_append, llW_append, llT_append, llZ_append, hW]
      simp only [complexify]; push_cast; ring_nf
    · simp only [llProfiles, llProfilesR, h]
      rw [llH_append, llW_append, llT_append, llZ_append, hW]
      simp only [complexify]; push_cast; ring_nf
    · simp only [llProfiles, llProfilesR, h]
      rw [llS_append, llW_append, llT_append, llZ_append, hW]
      simp only [hS]; push_cast; ring_nf

theorem complexify_llArgs0 (I : LogLayerIdx nL nR ns r) (t : ℝ) (E : Space nL) (H : Space nR)
    (z : ℝ) (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) :
    llArgs0 I (complexify (Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
      (fun _ : Fin 1 => z)) (layerPar ord p es W))) =
      complexify (Fin.append (Fin.append ord (llProfilesR0 I t z W es)) (fun _ : Fin 1 => (0 : ℝ))) := by
  rw [complexify_layerArgs]
  unfold llArgs0
  rw [complexify_append, complexify_append]
  have hW : complexify (layerPar ord p es W) (Fin.last _) = (W : ℂ) := by
    show ((layerPar ord p es W (Fin.last _) : ℝ) : ℂ) = _; rw [layerPar_W]
  have hS : ∀ i, complexify (layerPar ord p es W) (Fin.castSucc (Fin.natAdd (k + 1) i)) = (es i : ℂ) := by
    intro i; show ((layerPar ord p es W _ : ℝ) : ℂ) = _; rw [layerPar_s]
  congr 2
  · rw [llOrd_append]
    funext i
    show ((layerPar ord p es W _ : ℝ) : ℂ) = _
    rw [layerPar_ord]; rfl
  · funext j
    show _ = ((llProfilesR0 I t z W es j : ℝ) : ℂ)
    rcases h : I.τ.symm j with i | i | s
    · simp [llProfiles0, llProfilesR0, h]
    · simp [llProfiles0, llProfilesR0, h]
    · simp only [llProfiles0, llProfilesR0, h]
      rw [llS_append, llW_append, llT_append, llZ_append, hW]
      simp only [hS]; push_cast; ring_nf

/-- Real values of the one-rate field at real block arguments. -/
theorem logLayerField_realValue (I : LogLayerIdx nL nR ns r) (F : BoundedAnalyticField (k + r + 1))
    (Da : ℕ) (Amax : ℝ) (hA : 0 < Amax) (t : ℝ) (E : Space nL) (H : Space nR) (z : ℝ)
    (ord : Space k) (p : ℝ) (es : Space ns) (W : ℝ) :
    (logLayerField I F Da Amax hA).realValue (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => t) E) H) (fun _ : Fin 1 => z)) (layerPar ord p es W)) =
      Da * p * (F.realValue (Fin.append (Fin.append ord (llProfilesR I t E H z W es))
        (fun _ : Fin 1 => (0 : ℝ))) -
        F.realValue (Fin.append (Fin.append ord (llProfilesR0 I t z W es)) (fun _ : Fin 1 => (0 : ℝ)))) := by
  show ((Da : ℂ) * llP nL nR ns k (complexify _) * (F.value (llArgs I (complexify _)) -
    F.value (llArgs0 I (complexify _)))).re = _
  rw [complexify_llArgs, complexify_llArgs0, complexify_layerArgs, llP_append]
  have hp : complexify (layerPar ord p es W) (Fin.castSucc (Fin.castAdd ns (Fin.last k))) = (p : ℂ) := by
    show ((layerPar ord p es W _ : ℝ) : ℂ) = _; rw [layerPar_p]
  rw [hp, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re]
  rfl

/-- Data of a one-rate logarithmic layer spec. -/
structure LogLayerData (nL nR ns r k : ℕ) where
  I : LogLayerIdx nL nR ns r
  wL : Fin nL → ℕ
  wL_pos : ∀ i, 0 < wL i
  wR : Fin nR → ℕ
  wR_pos : ∀ i, 0 < wR i
  Da : ℕ
  Da_pos : 0 < Da
  factor : BoundedAnalyticField (k + r + 1)
  Amax : ℝ
  Amax_pos : 0 < Amax
  stateRadius : ℝ
  stateRadius_pos : 0 < stateRadius
  slack : ℝ
  slack_pos : 0 < slack
  parameterCenter : Space (layerParDim k ns)
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  profileRadius : ℝ
  profileRadius_pos : 0 < profileRadius
  room : ∀ (t z : ℂ) (E : ComplexSpace nL) (H : ComplexSpace nR) (η : ComplexSpace (layerParDim k ns)),
    (∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < slack) →
    ‖E‖ < profileRadius → ‖H‖ < profileRadius →
    ‖z - ((0 : ℝ) : ℂ)‖ < stateRadius + 2 * slack →
    ‖η - complexify parameterCenter‖ < parameterRadius →
      Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
        (fun _ : Fin 1 => z)) η ∈ (logLayerField I factor Da Amax Amax_pos).domain

namespace LogLayerData

variable (L : LogLayerData nL nR ns r k)

/-- The layer spec. -/
def spec : LayerSpec where
  left := ⟨nL, L.wL, L.wL_pos⟩
  right := ⟨nR, L.wR, L.wR_pos⟩
  ordinaryDimension := layerParDim k ns
  base := zeroBase _ 0 L.stateRadius L.slack L.stateRadius_pos L.slack_pos L.parameterCenter
    L.parameterRadius L.parameterRadius_pos
  field := logLayerField L.I L.factor L.Da L.Amax L.Amax_pos
  profileRadius := L.profileRadius
  profileRadius_positive := L.profileRadius_pos
  zero_layers := fun t z η => logLayerField_zero_layers _ _ _ _ _ t z η
  larger_room := fun t z E H η ht hE hH hz hη => L.room t z E H η ht hE hH hz hη

theorem spec_base_zero : ∀ w, L.spec.base.field.realValue w = 0 := fun w => zeroField_realValue _ w

end LogLayerData

#print axioms LogLayerData.spec
#print axioms logLayerField_realValue

end Hilbert16.TerminalAnnuli
