import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerPassages
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# One-rate passages are logarithmic trajectories

The converse of the one-rate recovery identity: with fast left amplitudes at
`(θ_L, v_L)` and fast right amplitudes after cancellation, the reassembled
profiles at every normalized state `z` and clock ratio `W` with `κ W = p L`
are the logarithmic profiles at clock `θ_L + L t` and state
`v_L + p L t + z`. Hence the chosen one-rate passage, shifted by the mean
drift, solves the logarithmic equation on the whole clock interval, and so
does the trajectory built from admitted `layerArgsFrom` arguments.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

/-- The one-rate profile identity at every normalized state. -/
theorem log_layer_profiles_identity (L : LogLayerData nL nR ns r k) (a : Fin r → ℚ)
    (ord : Space k) (p : ℝ) (χ : Space r) (θL vL Llen : ℝ)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0)
    (W : ℝ) (hκW : (L.I.κ : ℝ) * W = p * Llen)
    (es : Space ns)
    (hxs : es = fun s => χ (L.I.τ (.inr (.inr s))) *
      Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
        ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL))
    (x : LayerPoint L.spec)
    (hxq : layerRate _ _ _ x = Llen / (L.Da : ℝ))
    (hxE : layerLeft _ _ _ x = fun i => χ (L.I.τ (.inl i)) *
      Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL))
    (hxH : layerRight _ _ _ x = fun i => χ (L.I.τ (.inr (.inl i))) *
      Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * (θL + Llen) +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p * Llen)))
    (t z : ℝ) :
    llProfilesR L.I t
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x))
      z W es =
      logTrajProfiles a L.I.β χ (θL + Llen * t) (vL + p * Llen * t + z) := by
  have hwl : L.spec.left.weight = L.wL := rfl
  have hwr : L.spec.right.weight = L.wR := rfl
  have hDa0 : ((L.Da : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr L.Da_pos)
  funext j
  rcases hj : L.I.τ.symm j with i | i | s
  · obtain rfl : j = L.I.τ (.inl i) := by rw [← hj, Equiv.apply_symm_apply]
    simp only [llProfilesR, hj]
    rw [hxq, hxE]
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
    rw [hxq, hxH]
    simp only [layerProfiles, logTrajProfiles]
    rw [hwr, wR_eq]
    have haR : 0 < ((a (L.I.τ (.inr (.inl i)))) : ℝ) := by exact_mod_cast hright i
    rw [abs_of_pos haR]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    rw [hκW]
    field_simp
    ring
  · obtain rfl : j = L.I.τ (.inr (.inr s)) := by rw [← hj, Equiv.apply_symm_apply]
    have hxs_s : es s = χ (L.I.τ (.inr (.inr s))) *
        Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
          ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL) :=
      congrFun hxs s
    simp only [llProfilesR, hj]
    rw [hxs_s]
    simp only [logTrajProfiles]
    rw [hslow s]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [hκW]
    ring

/-- The chosen one-rate passage, shifted by the mean drift, is a logarithmic
trajectory on the whole clock interval. -/
theorem log_layer_inverse_recovery (L : LogLayerData nL nR ns r k) (M : LayerRoom L.spec)
    (a : Fin r → ℚ) (ord : Space k) (p : ℝ) (χ : Space r)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0)
    (θL vL Llen : ℝ) (hL : 0 < Llen)
    (es : Space ns)
    (hxs : es = fun s => χ (L.I.τ (.inr (.inr s))) *
      Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
        ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL))
    (hκ : (L.I.κ : ℝ) * |p| = p)
    (x : LayerPoint L.spec) (hx : x ∈ M.domain)
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, L.factor.realValue (Fin.append (Fin.append ord
      (llProfilesR0 L.I t (M.solution x t) (|p| * Llen) es)) (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hxq : layerRate _ _ _ x = Llen / (L.Da : ℝ))
    (hxE : layerLeft _ _ _ x = fun i => χ (L.I.τ (.inl i)) *
      Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL))
    (hxH : layerRight _ _ _ x = fun i => χ (L.I.τ (.inr (.inl i))) *
      Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * (θL + Llen) +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL +
        ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p * Llen)))
    (hxP : layerParam _ _ _ x = layerPar ord p es (|p| * Llen)) :
    ∀ ϑ ∈ Icc θL (θL + Llen), HasDerivAt
      (fun ϑ => vL + p * (ϑ - θL) + M.solution x ((ϑ - θL) / Llen))
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ
          (vL + p * (ϑ - θL) + M.solution x ((ϑ - θL) / Llen))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  intro ϑ hϑ
  set t := (ϑ - θL) / Llen with ht
  have htI : t ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith [hϑ.1]) hL.le
    · rw [div_le_one hL]; linarith [hϑ.2]
  have hz := ((M.solution_spec x hx).2 t htI).1
  have hlin : HasDerivAt (fun ϑ : ℝ => (ϑ - θL) / Llen) (1 / Llen) ϑ := by
    simpa using ((hasDerivAt_id ϑ).sub_const θL).div_const Llen
  have hcomp := hz.comp ϑ hlin
  have hd := ((hasDerivAt_const ϑ vL).add (((hasDerivAt_id ϑ).sub_const θL).const_mul
    p)).add hcomp
  have hfun : (((fun _ : ℝ => vL) + fun y => p * (id y - θL)) +
      M.solution x ∘ fun ϑ => (ϑ - θL) / Llen) =
      fun ϑ => vL + p * (ϑ - θL) + M.solution x ((ϑ - θL) / Llen) := by
    funext s; simp
  rw [hfun] at hd
  convert hd using 1
  have hκW : (L.I.κ : ℝ) * (|p| * Llen) = p * Llen := by
    calc (L.I.κ : ℝ) * (|p| * Llen) = ((L.I.κ : ℝ) * |p|) * Llen := by ring
      _ = p * Llen := by rw [hκ]
  have hfin : ∀ Φ : ℝ, (Llen / (L.Da : ℝ)) * ((L.Da : ℝ) * p * (Φ - 1)) =
      Llen * (p * (Φ - 1)) := by
    intro Φ
    have hDa0 : ((L.Da : ℕ) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr L.Da_pos)
    field_simp
  have hfield : layerField L.spec x t (M.solution x t) = Llen * (p *
      (L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ (θL + Llen * t)
          (vL + p * Llen * t + M.solution x t))) (fun _ : Fin 1 => (0 : ℝ))) - 1)) := by
    unfold layerField layerArgs
    rw [LogLayerData.spec_base_zero L, hxP]
    show 0 + layerRate _ _ _ x * L.spec.field.realValue (Fin.append (Fin.append
      (Fin.append (Fin.append (fun _ : Fin 1 => t)
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
      (fun _ : Fin 1 => (M.solution x t)))
      (layerPar ord p es (|p| * Llen))) =
      Llen * (p * (L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ (θL + Llen * t)
          (vL + p * Llen * t + M.solution x t))) (fun _ : Fin 1 => (0 : ℝ))) - 1))
    have key : L.spec.field.realValue (Fin.append (Fin.append (Fin.append (Fin.append
      (fun _ : Fin 1 => t)
      (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x)))
      (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x)))
      (fun _ : Fin 1 => (M.solution x t)))
      (layerPar ord p es (|p| * Llen))) =
        (L.Da : ℝ) * p *
        (L.factor.realValue (Fin.append (Fin.append ord
          (llProfilesR L.I t
            (layerProfiles L.spec.left (layerRate _ _ _ x) t (layerLeft _ _ _ x))
            (layerProfiles L.spec.right (layerRate _ _ _ x) (1 - t) (layerRight _ _ _ x))
            (M.solution x t) (|p| * Llen) es))
          (fun _ : Fin 1 => (0 : ℝ))) -
        L.factor.realValue (Fin.append (Fin.append ord
          (llProfilesR0 L.I t (M.solution x t) (|p| * Llen) es))
          (fun _ : Fin 1 => (0 : ℝ)))) :=
      logLayerField_realValue L.I L.factor L.Da L.Amax L.Amax_pos _ _ _ _ _ _ _ _
    rw [key, log_layer_profiles_identity L a ord p χ θL vL Llen wL_eq wR_eq hleft
      hright hslow (|p| * Llen) hκW es hxs x hxq hxE hxH, hΦ0 t htI, hxq, zero_add, hfin]
  have hθt : θL + Llen * t = ϑ := by rw [ht]; field_simp; ring
  have hAt : p * Llen * t = p * (ϑ - θL) := by rw [ht]; field_simp
  rw [hfield, hθt, hAt]
  field_simp
  ring

#print axioms log_layer_profiles_identity
#print axioms log_layer_inverse_recovery

end Hilbert16.TerminalAnnuli
