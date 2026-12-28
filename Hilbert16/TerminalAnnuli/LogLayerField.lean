import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.ZeroBase
/-!
# The one-rate logarithmic layer field

In a one-rate passage of a logarithmic system the fast layers carry their
charge decay outside the field, while the slow layers and the clock ratio
`W` enter as ordinary parameters. With time `t`, fast left amplitudes `E`,
fast right amplitudes `H`, state `z` and parameters `η = (ord, p, slow, W)`,
the profiles are `E_i e^{β(κWt + z)}`, `H_i e^{β(-κW(1-t) + z)}` and
`e_s e^{β(κWt + z)}`; the field is `D_a p (F(ord, Y) − F(ord, Y_{fast=0}))`,
which vanishes at zero fast layers for every argument.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {nL nR ns r k : ℕ}

/-- Parameter dimension: ordinary block, amplitude, slow amplitudes, clock ratio. -/
abbrev layerParDim (k ns : ℕ) : ℕ := ((k + 1) + ns) + 1

section Proj

variable (nL nR ns k)

/-- Argument space of the one-rate logarithmic field. -/
abbrev LLArg := ComplexSpace (1 + nL + nR + 1 + layerParDim k ns)

def llT (w : LLArg nL nR ns k) : ℂ := w (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _
  (Fin.castAdd _ (0 : Fin 1)))))

def llE (w : LLArg nL nR ns k) : ComplexSpace nL := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd 1 i))))

def llH (w : LLArg nL nR ns k) : ComplexSpace nR := fun i =>
  w (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd _ i)))

def llZ (w : LLArg nL nR ns k) : ℂ := w (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)))

def llOrd (w : LLArg nL nR ns k) : ComplexSpace k := fun i =>
  w (Fin.natAdd _ (Fin.castSucc (Fin.castAdd ns (Fin.castSucc i))))

def llP (w : LLArg nL nR ns k) : ℂ := w (Fin.natAdd _ (Fin.castSucc (Fin.castAdd ns (Fin.last k))))

def llS (w : LLArg nL nR ns k) : ComplexSpace ns := fun i =>
  w (Fin.natAdd _ (Fin.castSucc (Fin.natAdd (k + 1) i)))

def llW (w : LLArg nL nR ns k) : ℂ := w (Fin.natAdd _ (Fin.last _))

end Proj

theorem llCoord_analytic (j : Fin (1 + nL + nR + 1 + layerParDim k ns)) (w : LLArg nL nR ns k) :
    AnalyticAt ℂ (fun w : LLArg nL nR ns k => w j) w :=
  (ContinuousLinearMap.proj j : LLArg nL nR ns k →L[ℂ] ℂ).analyticAt w

/-- Index data of a one-rate logarithmic system: fast left, fast right and
slow layers, state weights and orientation. -/
structure LogLayerIdx (nL nR ns r : ℕ) where
  τ : Fin nL ⊕ (Fin nR ⊕ Fin ns) ≃ Fin r
  β : Fin r → ℚ
  κ : ℚ

/-- Reassembled profiles at a field argument. -/
def llProfiles (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) : ComplexSpace r := fun j =>
  match I.τ.symm j with
  | .inl i => llE nL nR ns k w i * Complex.exp ((I.β j : ℂ) * ((I.κ : ℂ) *
      llW nL nR ns k w * llT nL nR ns k w + llZ nL nR ns k w))
  | .inr (.inl i) => llH nL nR ns k w i * Complex.exp ((I.β j : ℂ) * (-((I.κ : ℂ) *
      llW nL nR ns k w * (1 - llT nL nR ns k w)) + llZ nL nR ns k w))
  | .inr (.inr s) => llS nL nR ns k w s * Complex.exp ((I.β j : ℂ) * ((I.κ : ℂ) *
      llW nL nR ns k w * llT nL nR ns k w + llZ nL nR ns k w))

/-- Reassembled profiles with the fast layers removed. -/
def llProfiles0 (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) : ComplexSpace r := fun j =>
  match I.τ.symm j with
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr s) => llS nL nR ns k w s * Complex.exp ((I.β j : ℂ) * ((I.κ : ℂ) *
      llW nL nR ns k w * llT nL nR ns k w + llZ nL nR ns k w))

/-- Analyticity of coordinate expressions. -/
macro "ll_anl" : tactic => `(tactic| repeat (first
  | exact llCoord_analytic _ _
  | exact analyticAt_const
  | apply AnalyticAt.mul
  | apply AnalyticAt.add
  | apply AnalyticAt.sub
  | apply AnalyticAt.neg
  | apply AnalyticAt.cexp))

theorem llProfiles_analytic (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) :
    AnalyticAt ℂ (llProfiles (k := k) I) w := by
  refine AnalyticAt.pi fun j => ?_
  rcases h : I.τ.symm j with i | i | s
  · simp only [llProfiles, h]
    unfold llE llW llT llZ
    ll_anl
  · simp only [llProfiles, h]
    unfold llH llW llT llZ
    ll_anl
  · simp only [llProfiles, h]
    unfold llS llW llT llZ
    ll_anl

theorem llProfiles0_analytic (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) :
    AnalyticAt ℂ (llProfiles0 (k := k) I) w := by
  refine AnalyticAt.pi fun j => ?_
  rcases h : I.τ.symm j with i | i | s
  · simp only [llProfiles0, h]; fun_prop
  · simp only [llProfiles0, h]; fun_prop
  · simp only [llProfiles0, h]
    unfold llS llW llT llZ
    ll_anl

/-- Factor arguments of the one-rate field. -/
def llArgs (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (llOrd nL nR ns k w) (llProfiles I w)) (fun _ : Fin 1 => (0 : ℂ))

/-- Factor arguments with the fast layers removed. -/
def llArgs0 (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) : ComplexSpace (k + r + 1) :=
  Fin.append (Fin.append (llOrd nL nR ns k w) (llProfiles0 I w)) (fun _ : Fin 1 => (0 : ℂ))

theorem llOrd_analytic (w : LLArg nL nR ns k) : AnalyticAt ℂ (llOrd nL nR ns k) w :=
  AnalyticAt.pi fun i => llCoord_analytic _ w

theorem append3_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    {f : X → ComplexSpace k} {g : X → ComplexSpace r} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun x => Fin.append (Fin.append (f x) (g x)) (fun _ : Fin 1 => (0 : ℂ))) x := by
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) l).analyticAt _).comp hf
    · simp only [Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) l).analyticAt _).comp hg
  · simp only [Fin.append_right]; exact analyticAt_const

theorem llArgs_analytic (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) :
    AnalyticAt ℂ (llArgs I) w :=
  append3_analytic (llOrd_analytic w) (llProfiles_analytic I w)

theorem llArgs0_analytic (I : LogLayerIdx nL nR ns r) (w : LLArg nL nR ns k) :
    AnalyticAt ℂ (llArgs0 I) w :=
  append3_analytic (llOrd_analytic w) (llProfiles0_analytic I w)

/-- Real field arguments give real factor arguments. -/
theorem llProfiles_real (I : LogLayerIdx nL nR ns r) (x : Space (1 + nL + nR + 1 + layerParDim k ns))
    (j : Fin r) : (llProfiles (k := k) I (fun i => (x i : ℂ)) j).im = 0 := by
  simp only [llProfiles]
  rcases I.τ.symm j with i | i | s <;>
  · simp only [llE, llH, llS, llW, llT, llZ]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast]
    first
    | (rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im])
    | (rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im])

theorem llProfiles0_real (I : LogLayerIdx nL nR ns r) (x : Space (1 + nL + nR + 1 + layerParDim k ns))
    (j : Fin r) : (llProfiles0 (k := k) I (fun i => (x i : ℂ)) j).im = 0 := by
  simp only [llProfiles0]
  rcases I.τ.symm j with i | i | s
  · simp
  · simp
  · simp only [llS, llW, llT, llZ]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- The one-rate logarithmic layer field. -/
def logLayerField (I : LogLayerIdx nL nR ns r) (F : BoundedAnalyticField (k + r + 1)) (Da : ℕ)
    (Amax : ℝ) (hA : 0 < Amax) : BoundedAnalyticField (1 + nL + nR + 1 + layerParDim k ns) where
  domain := {w | ‖llP nL nR ns k w‖ < Amax} ∩ (llArgs I ⁻¹' F.domain ∩ llArgs0 I ⁻¹' F.domain)
  domain_open := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_lt ((continuous_apply _).norm) continuous_const
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (llArgs_analytic I w).continuousAt)
    · exact F.domain_open.preimage
        (continuous_iff_continuousAt.mpr fun w => (llArgs0_analytic I w).continuousAt)
  value := fun w => (Da : ℂ) * llP nL nR ns k w * (F.value (llArgs I w) - F.value (llArgs0 I w))
  analytic := by
    intro w hw
    obtain ⟨_, h1, h2⟩ := hw
    apply (analyticAt_const.mul (llCoord_analytic _ w)).mul
    apply AnalyticAt.sub
    · exact AnalyticAt.comp (g := F.value) (f := llArgs I) (F.analytic _ h1) (llArgs_analytic I w)
    · exact AnalyticAt.comp (g := F.value) (f := llArgs0 I) (F.analytic _ h2) (llArgs0_analytic I w)
  bound := (Da : ℝ) * Amax * (2 * F.bound) + 1
  bound_positive := by have := F.bound_positive; positivity
  bounded := by
    intro w hw
    obtain ⟨h0, h1, h2⟩ := hw
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hd : ‖F.value (llArgs I w) - F.value (llArgs0 I w)‖ ≤ 2 * F.bound := by
      calc _ ≤ ‖F.value (llArgs I w)‖ + ‖F.value (llArgs0 I w)‖ := norm_sub_le _ _
        _ ≤ F.bound + F.bound := add_le_add (F.bounded _ h1) (F.bounded _ h2)
        _ = 2 * F.bound := by ring
    have := mul_le_mul (mul_le_mul_of_nonneg_left (le_of_lt h0) (Nat.cast_nonneg Da)) hd
      (norm_nonneg _) (by positivity)
    linarith
  real_values := by
    intro x hx
    obtain ⟨_, h1, h2⟩ := hx
    have hreal : ∀ y : ComplexSpace (k + r + 1), (∀ j, (y j).im = 0) →
        (fun j => ((y j).re : ℂ)) = y := by
      intro y hy
      funext j
      exact Complex.ext (by simp) (by simp [hy j])
    have hargs : ∀ (g : ComplexSpace r) , (∀ j, (g j).im = 0) →
        ∀ j, (Fin.append (Fin.append (llOrd nL nR ns k (fun i => (x i : ℂ))) g)
          (fun _ : Fin 1 => (0 : ℂ)) j).im = 0 := by
      intro g hg j
      refine Fin.addCases (fun m => ?_) (fun m => ?_) j
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp [llOrd]
        · simp only [Fin.append_left, Fin.append_right]; exact hg m
      · simp
    have hv1 : (F.value (llArgs I (fun j => (x j : ℂ)))).im = 0 := by
      have hA1 : ∀ j, (llArgs I (fun j => (x j : ℂ)) j).im = 0 := hargs _ (llProfiles_real I x)
      have h := F.real_values (fun j => (llArgs I (fun j => (x j : ℂ)) j).re)
        (by rw [hreal _ hA1]; exact h1)
      rwa [hreal _ hA1] at h
    have hv2 : (F.value (llArgs0 I (fun j => (x j : ℂ)))).im = 0 := by
      have hA2 : ∀ j, (llArgs0 I (fun j => (x j : ℂ)) j).im = 0 := hargs _ (llProfiles0_real I x)
      have h := F.real_values (fun j => (llArgs0 I (fun j => (x j : ℂ)) j).re)
        (by rw [hreal _ hA2]; exact h2)
      rwa [hreal _ hA2] at h
    simp only [Complex.mul_im, Complex.sub_im, hv1, hv2, sub_zero, mul_zero, zero_add]
    simp [llP]

/-- Zero fast layers give zero field, for every time, state and parameter. -/
theorem logLayerField_zero_layers (I : LogLayerIdx nL nR ns r) (F : BoundedAnalyticField (k + r + 1))
    (Da : ℕ) (Amax : ℝ) (hA : 0 < Amax) (t z : ℂ) (η : ComplexSpace (layerParDim k ns)) :
    (logLayerField I F Da Amax hA).value (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) 0) 0) (fun _ : Fin 1 => z)) η) = 0 := by
  have hp : llProfiles (k := k) I (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace nL)) (0 : ComplexSpace nR))
      (fun _ : Fin 1 => z)) η) = llProfiles0 I (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (0 : ComplexSpace nL)) (0 : ComplexSpace nR))
      (fun _ : Fin 1 => z)) η) := by
    funext j
    simp only [llProfiles, llProfiles0]
    rcases I.τ.symm j with i | i | s
    · simp [llE]
    · simp [llH]
    · rfl
  show (Da : ℂ) * _ * (F.value (llArgs I _) - F.value (llArgs0 I _)) = 0
  rw [llArgs, llArgs0, hp, sub_self, mul_zero]

#print axioms llProfiles_analytic
#print axioms logLayerField
#print axioms logLayerField_zero_layers

end Hilbert16.TerminalAnnuli
