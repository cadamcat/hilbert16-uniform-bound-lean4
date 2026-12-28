import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# Logarithmic trajectories are one-rate layer passages

Let `v` solve `v' = p F(X(θ))` on `[θ_L, θ_L + L]`, with profiles
`X_j(θ) = χ_j exp(a_j θ + β_j v(θ))` and `F` one at slow-only profiles.
The normalized state `z(t) = v(θ_L + L t) - v(θ_L) - p L t` solves the
one-rate layer equation of the logarithmic layer data, at rate `q = L / D_a`,
left amplitudes `X_j(θ_L)`, right amplitudes `X_j(θ_R) e^{-β_j z(1)}` and
ordinary parameters `(ord, p, slow amplitudes at θ_L, |p| L)`. The fast decay
carries only the clock powers `|a|` through the integer charge weights, while
the `β κ W` clock factors in the reassembled profiles carry the drift; both
the left `+κWt` factor and the right `-κW(1-t)` factor demand the same drift
`D = κW`, met by `W = |p| L` and the signing `κ|p| = p`.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

/-- The recovery identity for one-rate logarithmic layers. -/
theorem log_layer_recovery (L : LogLayerData nL nR ns r k)
    (a β : Fin r → ℚ) (χ : Fin r → ℝ) (ord : Space k) (p : ℝ)
    (hβ : L.I.β = β)
    (hκ : (L.I.κ : ℝ) * |p| = p)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0)
    (v : ℝ → ℝ) (θL Llen : ℝ) (hL : 0 < Llen)
    (es : Space ns)
    (hxs : es = fun s => logTrajProfiles a β χ θL (v θL) (L.I.τ (.inr (.inr s))))
    (hv : ∀ θ ∈ Icc θL (θL + Llen), HasDerivAt v
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a β χ θ (v θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, L.factor.realValue (Fin.append (Fin.append ord
      (llProfilesR0 L.I t (v (θL + Llen * t) - v θL - p * Llen * t) (|p| * Llen) es))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (x : LayerPoint L.spec)
    (hxq : layerRate _ _ _ x = Llen / (L.Da : ℝ))
    (hxE : layerLeft _ _ _ x =
      fun i => logTrajProfiles a β χ θL (v θL) (L.I.τ (.inl i)))
    (hxH : layerRight _ _ _ x = fun i =>
      logTrajProfiles a β χ (θL + Llen) (v (θL + Llen)) (L.I.τ (.inr (.inl i))) *
        Real.exp (-(β (L.I.τ (.inr (.inl i))) : ℝ) * (v (θL + Llen) - v θL - p * Llen)))
    (hxP : layerParam _ _ _ x = layerPar ord p es (|p| * Llen)) :
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => v (θL + Llen * t) - v θL - p * Llen * t)
      (layerField L.spec x t (v (θL + Llen * t) - v θL - p * Llen * t)) t := by
  intro t ht
  have hDa0 : ((L.Da : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr L.Da_pos)
  have hθ : θL + Llen * t ∈ Icc θL (θL + Llen) := by
    constructor
    · nlinarith [ht.1]
    · nlinarith [ht.2]
  have hlin : HasDerivAt (fun t : ℝ => θL + Llen * t) Llen t := by
    simpa using ((hasDerivAt_id t).const_mul Llen).const_add θL
  have hcomp := (hv _ hθ).comp t hlin
  have hd := (hcomp.sub_const (v θL)).sub ((hasDerivAt_id t).const_mul (p * Llen))
  have hfun : ((fun x => (v ∘ fun t => θL + Llen * t) x - v θL) - fun y => p * Llen * id y) =
      (fun t => v (θL + Llen * t) - v θL - p * Llen * t) := by
    funext s; simp
  rw [hfun] at hd
  convert hd using 1
  have hκW : (L.I.κ : ℝ) * (|p| * Llen) = p * Llen := by
    calc (L.I.κ : ℝ) * (|p| * Llen) = ((L.I.κ : ℝ) * |p|) * Llen := by ring
      _ = p * Llen := by rw [hκ]
  have hwl : L.spec.left.weight = L.wL := rfl
  have hwr : L.spec.right.weight = L.wR := rfl
  have hprof : llProfilesR L.I t
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x))
      (v (θL + Llen * t) - v θL - p * Llen * t) (|p| * Llen) es =
      logTrajProfiles a β χ (θL + Llen * t) (v (θL + Llen * t)) := by
    funext j
    rcases hj : L.I.τ.symm j with i | i | s
    · obtain rfl : j = L.I.τ (.inl i) := by rw [← hj, Equiv.apply_symm_apply]
      simp only [llProfilesR, hj]
      rw [hβ, hxq, hxE]
      simp only [layerProfiles, logTrajProfiles]
      rw [hwl, wL_eq]
      have haR : ((a (L.I.τ (.inl i))) : ℝ) < 0 := by exact_mod_cast hleft i
      rw [abs_of_neg haR]
      rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hκW]
      field_simp
      ring
    · obtain rfl : j = L.I.τ (.inr (.inl i)) := by rw [← hj, Equiv.apply_symm_apply]
      simp only [llProfilesR, hj]
      rw [hβ, hxq, hxH]
      simp only [layerProfiles, logTrajProfiles]
      rw [hwr, wR_eq]
      have haR : 0 < ((a (L.I.τ (.inr (.inl i)))) : ℝ) := by exact_mod_cast hright i
      rw [abs_of_pos haR]
      rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2
      rw [hκW]
      field_simp
      ring
    · obtain rfl : j = L.I.τ (.inr (.inr s)) := by rw [← hj, Equiv.apply_symm_apply]
      have hxs_s : es s = logTrajProfiles a β χ θL (v θL) (L.I.τ (.inr (.inr s))) :=
        congrFun hxs s
      simp only [llProfilesR, hj]
      rw [hβ, hxs_s]
      simp only [logTrajProfiles]
      rw [hslow s]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      rw [hκW]
      ring
  have hfin : ∀ Φ : ℝ, (Llen / (L.Da : ℝ)) * ((L.Da : ℝ) * p * (Φ - 1)) =
      Llen * (p * Φ - p) := by
    intro Φ
    field_simp
  have hfield : layerField L.spec x t (v (θL + Llen * t) - v θL - p * Llen * t) =
      Llen * (p * L.factor.realValue (Fin.append
      (Fin.append ord (logTrajProfiles a β χ (θL + Llen * t) (v (θL + Llen * t))))
      (fun _ : Fin 1 => (0 : ℝ))) - p) := by
    unfold layerField layerArgs
    rw [LogLayerData.spec_base_zero L, hxP]
    show 0 + layerRate _ _ _ x * L.spec.field.realValue (Fin.append (Fin.append
      (Fin.append (Fin.append (fun _ : Fin 1 => t)
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
      (fun _ : Fin 1 => (v (θL + Llen * t) - v θL - p * Llen * t)))
      (layerPar ord p es (|p| * Llen))) =
      Llen * (p * L.factor.realValue (Fin.append
      (Fin.append ord (logTrajProfiles a β χ (θL + Llen * t) (v (θL + Llen * t))))
      (fun _ : Fin 1 => (0 : ℝ))) - p)
    have key : L.spec.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => t)
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
      (fun _ : Fin 1 => (v (θL + Llen * t) - v θL - p * Llen * t)))
      (layerPar ord p es (|p| * Llen))) =
        (L.Da : ℝ) * p *
        (L.factor.realValue (Fin.append (Fin.append ord
          (llProfilesR L.I t
            (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x))
            (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x))
            (v (θL + Llen * t) - v θL - p * Llen * t) (|p| * Llen) es))
          (fun _ : Fin 1 => (0 : ℝ))) -
        L.factor.realValue (Fin.append (Fin.append ord
          (llProfilesR0 L.I t (v (θL + Llen * t) - v θL - p * Llen * t) (|p| * Llen) es))
          (fun _ : Fin 1 => (0 : ℝ)))) :=
      logLayerField_realValue L.I L.factor L.Da L.Amax L.Amax_pos _ _ _ _ _ _ _ _
    rw [key, hprof, hΦ0 t ht, hxq, zero_add, hfin]
  rw [hfield]
  ring

#print axioms log_layer_recovery

end Hilbert16.TerminalAnnuli
