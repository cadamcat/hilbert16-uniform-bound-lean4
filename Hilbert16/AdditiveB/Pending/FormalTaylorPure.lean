import Hilbert16.AdditiveB.FormalDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalBox
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Pure state increments of the field have zero formal Taylor coefficients -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As `additiveBFieldTaylor_pure_increment` (`Pending/ResidualPureIncrement.lean`),
with the independent slow arguments in place of the lateral ones. For `x` in the field box the
profiles without the clock correction have norm `< S.profileRadius`, the state slot is within
`S.stateRadius` of `S.stateCenter`, the ordinary slots within `S.parameterRadius` of the center
(the box bounds the vector `(state, ordinary) - additiveBSlowCenter S` in the sup norm). By
`S.zero_fast` the function `y ↦ residualFormalFieldValue S x (fast y) (formalState S x + y last)`
vanishes near `0` on `{fast y = 0}`; a multi-index with zero fast part differentiates only along
`Fin.last`, so its jet at `0` vanishes. The vanishing is proved for an arbitrary word of last
directions by induction: along the line the jet of order `k` is the `k`-th derivative of the
zero line function, and the jet remains analytic at the line points because the field is
holomorphic on an open set containing the whole segment. -/

/-- A word of directions that is constantly `i₀` probes the function only along the complex
line `ℂ • Pi.single i₀ 1`. If the function vanishes at every point of that line segment and is
analytic at each of them, then every such jet vanishes on the segment, and the jets themselves
stay analytic at the segment points. -/
private theorem jet_line_zero {s : ℕ} (i₀ : Fin s) (F : ComplexSpace s → ℂ) (ρ : ℝ)
    (hvanish : ∀ t : ℂ, ‖t‖ < ρ → F (t • Pi.single i₀ (1 : ℂ)) = 0)
    (hanal : ∀ t : ℂ, ‖t‖ < ρ → AnalyticAt ℂ F (t • Pi.single i₀ (1 : ℂ))) :
    ∀ (w : List (Fin s)), (∀ i ∈ w, i = i₀) → ∀ t : ℂ, ‖t‖ < ρ →
      complexProfileJet w F (t • Pi.single i₀ (1 : ℂ)) = 0 ∧
      AnalyticAt ℂ (complexProfileJet w F) (t • Pi.single i₀ (1 : ℂ)) := by
  intro w
  induction w with
  | nil =>
    intro _ t ht
    exact ⟨hvanish t ht, hanal t ht⟩
  | cons i rest IH =>
    intro hw t ht
    have hi : i₀ = i := (hw i List.mem_cons_self).symm
    subst hi
    have IHall := IH (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    have hJval := (IHall t ht).1
    have hJan := (IHall t ht).2
    refine ⟨?_, ?_⟩
    · show fderiv ℂ (complexProfileJet rest F)
          (t • Pi.single i₀ (1 : ℂ)) (Pi.single i₀ (1 : ℂ) : ComplexSpace s) = 0
      set L := (ContinuousLinearMap.id ℂ ℂ).smulRight
          (Pi.single i₀ (1 : ℂ) : ComplexSpace s) with hL
      have hLapp : ∀ τ : ℂ, L τ = τ • Pi.single i₀ (1 : ℂ) := fun _ => rfl
      have hγ0 : (t • Pi.single i₀ (1 : ℂ)) + L 0 = t • Pi.single i₀ (1 : ℂ) := by
        rw [hLapp, zero_smul, add_zero]
      have hdJ : HasFDerivAt (complexProfileJet rest F)
          (fderiv ℂ (complexProfileJet rest F)
            ((t • Pi.single i₀ (1 : ℂ)) + L 0))
          ((t • Pi.single i₀ (1 : ℂ)) + L 0) := by
        rw [hγ0]
        exact hJan.differentiableAt.hasFDerivAt
      have hγd : HasFDerivAt (fun τ : ℂ => (t • Pi.single i₀ (1 : ℂ)) + L τ) L 0 :=
        (L.hasFDerivAt : HasFDerivAt L L 0).const_add _
      have hcomp := hdJ.comp 0 hγd
      have hd0 : HasDerivAt (fun τ : ℂ => (complexProfileJet rest F)
          ((t • Pi.single i₀ (1 : ℂ)) + L τ))
          (((fderiv ℂ (complexProfileJet rest F)
            ((t • Pi.single i₀ (1 : ℂ)) + L 0)).comp L) 1) 0 := hcomp.hasDerivAt
      have hderiv : deriv (fun τ : ℂ => (complexProfileJet rest F)
          ((t • Pi.single i₀ (1 : ℂ)) + L τ)) 0 =
          fderiv ℂ (complexProfileJet rest F)
            (t • Pi.single i₀ (1 : ℂ)) (Pi.single i₀ (1 : ℂ)) := by
        rw [hd0.deriv, ContinuousLinearMap.comp_apply]
        have hL1 : L 1 = Pi.single i₀ (1 : ℂ) := by rw [hLapp, one_smul]
        rw [hL1, hγ0]
      have hev : (fun τ : ℂ => (complexProfileJet rest F)
          ((t • Pi.single i₀ (1 : ℂ)) + L τ)) =ᶠ[nhds 0] fun _ => (0 : ℂ) := by
        apply Metric.eventually_nhds_iff.mpr
        refine ⟨(ρ - ‖t‖) / 2, div_pos (by linarith) two_pos, fun τ hτ => ?_⟩
        have hτ' : ‖τ‖ < (ρ - ‖t‖) / 2 := by simpa using hτ
        have h1 : ‖t + τ‖ < ρ := by
          have h2 := norm_add_le t τ
          linarith
        show (complexProfileJet rest F) ((t • Pi.single i₀ (1 : ℂ)) + L τ) = 0
        rw [hLapp, ← add_smul]
        exact (IHall (t + τ) h1).1
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const] at hderiv
      exact hderiv.symm
    · show AnalyticAt ℂ (fun X => fderiv ℂ (complexProfileJet rest F) X
          (Pi.single i₀ (1 : ℂ) : ComplexSpace s)) (t • Pi.single i₀ (1 : ℂ))
      have h1 : AnalyticAt ℂ (fderiv ℂ (complexProfileJet rest F))
          (t • Pi.single i₀ (1 : ℂ)) := hJan.fderiv
      exact (ContinuousLinearMap.analyticAt
        (ContinuousLinearMap.apply ℂ ℂ (Pi.single i₀ (1 : ℂ) : ComplexSpace s))
        (fderiv ℂ (complexProfileJet rest F) (t • Pi.single i₀ (1 : ℂ)))).comp h1

/-- Slotwise insertion of analytic data into the four fast blocks of the field argument
is analytic: profiles and ordinary parameters are constant, the two lateral blocks are
coordinate projections, the state block is an affine coordinate. -/
private theorem analytic_fieldAppend {s m₀ m₁ m₂ m₄ : ℕ} (u : Fin m₀ → ℂ)
    (κ₁ : Fin m₁ → Fin s) (κ₂ : Fin m₂ → Fin s) (σ : ComplexSpace s → ℂ) (η : Fin m₄ → ℂ)
    (p : ComplexSpace s) (hσ : AnalyticAt ℂ σ p) :
    AnalyticAt ℂ (fun y => Fin.append (Fin.append (Fin.append (Fin.append
      u (fun i => y (κ₁ i))) (fun i => y (κ₂ i))) (fun _ : Fin 1 => σ y)) η) p := by
  refine AnalyticAt.pi fun j => ?_
  obtain ⟨jv, hjv⟩ := j
  rcases Nat.lt_or_ge jv (m₀ + m₁ + m₂ + 1) with h₁ | h₁
  · rw [show (⟨jv, hjv⟩ : Fin (m₀ + m₁ + m₂ + 1 + m₄)) = Fin.castAdd m₄ ⟨jv, h₁⟩ from rfl]
    simp only [Fin.append_left]
    rcases Nat.lt_or_ge jv (m₀ + m₁ + m₂) with h₂ | h₂
    · rw [show (⟨jv, h₁⟩ : Fin (m₀ + m₁ + m₂ + 1)) = Fin.castAdd 1 ⟨jv, h₂⟩ from rfl]
      simp only [Fin.append_left]
      rcases Nat.lt_or_ge jv (m₀ + m₁) with h₃ | h₃
      · rw [show (⟨jv, h₂⟩ : Fin (m₀ + m₁ + m₂)) = Fin.castAdd m₂ ⟨jv, h₃⟩ from rfl]
        simp only [Fin.append_left]
        rcases Nat.lt_or_ge jv m₀ with h₄ | h₄
        · rw [show (⟨jv, h₃⟩ : Fin (m₀ + m₁)) = Fin.castAdd m₁ ⟨jv, h₄⟩ from rfl]
          simp only [Fin.append_left]
          exact analyticAt_const
        · rw [show (⟨jv, h₃⟩ : Fin (m₀ + m₁)) =
              Fin.natAdd m₀ ⟨jv - m₀, by omega⟩ from by
            ext
            simp only [Fin.val_natAdd]
            omega]
          simp only [Fin.append_right]
          exact ((ContinuousLinearMap.proj (κ₁ ⟨jv - m₀, by omega⟩) : ComplexSpace s →L[ℂ] ℂ)).analyticAt p
      · rw [show (⟨jv, h₂⟩ : Fin (m₀ + m₁ + m₂)) =
            Fin.natAdd (m₀ + m₁) ⟨jv - (m₀ + m₁), by omega⟩ from by
          ext
          simp only [Fin.val_natAdd]
          omega]
        simp only [Fin.append_right]
        exact ((ContinuousLinearMap.proj (κ₂ ⟨jv - (m₀ + m₁), by omega⟩) : ComplexSpace s →L[ℂ] ℂ)).analyticAt p
    · rw [show (⟨jv, h₁⟩ : Fin (m₀ + m₁ + m₂ + 1)) =
          Fin.natAdd (m₀ + m₁ + m₂) ⟨jv - (m₀ + m₁ + m₂), by omega⟩ from by
        ext
        simp only [Fin.val_natAdd]
        omega]
      simp only [Fin.append_right]
      exact hσ
  · rw [show (⟨jv, hjv⟩ : Fin (m₀ + m₁ + m₂ + 1 + m₄)) =
        Fin.natAdd (m₀ + m₁ + m₂ + 1) ⟨jv - (m₀ + m₁ + m₂ + 1), by omega⟩ from by
      ext
      simp only [Fin.val_natAdd]
      omega]
    simp only [Fin.append_right]
    exact analyticAt_const

/-- Taylor coefficients of the field in the state increment alone vanish on the field box,
because `G(X, 0, 0, z) = 0`. Source: `06-additive.tex:62–79,252–256`. -/
theorem residualFormalTaylor_pure (S : AdditiveBSpec) (x : AdditiveBSlowArguments S)
    (hx : x ∈ residualFormalFieldBox S) (α : Fin (S.left.count + S.right.count + 1) → ℕ)
    (hα : ∀ i, α (Fin.castAdd 1 i) = 0) : residualFormalTaylor S x α = 0 := by
  have hbox : x ∈ additiveBFormalBox S (min S.profileRadius (1 / 2))
      (min S.parameterRadius S.stateRadius) := hx
  unfold additiveBFormalBox at hbox
  obtain ⟨hx1, hx2⟩ := hbox
  -- profile room without the clock correction
  have hprof : ‖formalProfiles S x‖ < S.profileRadius :=
    lt_of_lt_of_le hx1 (min_le_left S.profileRadius (1 / 2))
  have hP₀X : ‖(fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))‖ <
      S.profileRadius := by
    have hle : ∀ i : Fin S.slow.count,
        ‖formalProfiles S x (Fin.castAdd 1 i)‖ ≤ ‖formalProfiles S x‖ :=
      fun i => norm_le_pi_norm _ _
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hle) hprof
  -- state and ordinary room read off the second block of the box
  have hidx0 : Fin.castAdd S.ordinaryDimension (0 : Fin 1) =
      (0 : Fin (1 + S.ordinaryDimension)) := by
    ext; simp
  have hblock0 : x (Fin.natAdd (S.slow.count + 1) (0 : Fin (1 + S.ordinaryDimension))) =
      formalState S x := by rw [formalState, hidx0]
  have hcenter0 : additiveBSlowCenter S 0 = (S.stateCenter : ℂ) := by
    rw [additiveBSlowCenter, ← hidx0, Fin.append_left]
  have hsxd : ‖formalState S x - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    have h := norm_le_pi_norm ((fun i : Fin (1 + S.ordinaryDimension) =>
      x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) 0
    rw [Pi.sub_apply, hblock0, hcenter0] at h
    exact lt_of_le_of_lt h (lt_of_lt_of_le hx2 (min_le_right S.parameterRadius S.stateRadius))
  have hη₀ : ‖(fun i : Fin S.ordinaryDimension =>
      x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
      complexify S.parameterCenter‖ < S.parameterRadius := by
    have hle : ∀ i : Fin S.ordinaryDimension,
        ‖x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) -
          complexify S.parameterCenter i‖ ≤
        ‖(fun i : Fin (1 + S.ordinaryDimension) => x (Fin.natAdd (S.slow.count + 1) i)) -
          additiveBSlowCenter S‖ := by
      intro i
      have h := norm_le_pi_norm ((fun i : Fin (1 + S.ordinaryDimension) =>
        x (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) (Fin.natAdd 1 i)
      rw [Pi.sub_apply] at h
      simpa [additiveBSlowCenter, Fin.append_right] using h
    exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hle)
      (lt_of_lt_of_le hx2 (min_le_left S.parameterRadius S.stateRadius))
  have hst : ∀ t : ℂ,
      ‖t‖ < S.stateRadius - ‖formalState S x - (S.stateCenter : ℂ)‖ →
      ‖formalState S x + t - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    intro t ht
    have hrw : formalState S x + t - (S.stateCenter : ℂ) =
        (formalState S x - (S.stateCenter : ℂ)) + t := by ring
    rw [hrw]
    have hna := norm_add_le (formalState S x - (S.stateCenter : ℂ)) t
    linarith
  -- the fast slots of a line point vanish and the last slot is the parameter
  have hcastne : ∀ i : Fin (S.left.count + S.right.count),
      Fin.castAdd 1 i ≠ Fin.last (S.left.count + S.right.count) := by
    intro i h
    have h1 : (Fin.castAdd 1 i : ℕ) = S.left.count + S.right.count := by
      rw [h, Fin.val_last]
    rw [Fin.val_castAdd] at h1
    omega
  have hfast0 : ∀ (t : ℂ) (i : Fin (S.left.count + S.right.count)),
      (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
        (Fin.castAdd 1 i) = 0 := by
    intro t i
    simp [hcastne i]
  have hlast : ∀ t : ℂ,
      (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
        (Fin.last (S.left.count + S.right.count)) = t := by
    intro t
    simp
  -- vanishing of the field on the line through zero fast variables
  have hvanish : ∀ t : ℂ,
      ‖t‖ < S.stateRadius - ‖formalState S x - (S.stateCenter : ℂ)‖ →
      (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
          (formalState S x + y (Fin.last (S.left.count + S.right.count))))
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) = 0 := by
    intro t ht
    show residualFormalFieldValue S x
      (fun i : Fin (S.left.count + S.right.count) =>
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) (Fin.castAdd 1 i))
      (formalState S x +
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
          (Fin.last (S.left.count + S.right.count))) = 0
    rw [show (fun i : Fin (S.left.count + S.right.count) =>
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
          (Fin.castAdd 1 i)) =
        (0 : ComplexSpace (S.left.count + S.right.count)) from
      funext fun i => hfast0 t i, hlast t]
    show S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
        (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
        (fun i : Fin S.left.count =>
          (0 : ComplexSpace (S.left.count + S.right.count)) (Fin.castAdd S.right.count i)))
        (fun i : Fin S.right.count =>
          (0 : ComplexSpace (S.left.count + S.right.count)) (Fin.natAdd S.left.count i)))
        (fun _ : Fin 1 => formalState S x + t))
        (fun i : Fin S.ordinaryDimension =>
          x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))) = 0
    rw [show (fun i : Fin S.left.count =>
        (0 : ComplexSpace (S.left.count + S.right.count)) (Fin.castAdd S.right.count i)) =
        (0 : ComplexSpace S.left.count) from funext fun i => rfl,
      show (fun i : Fin S.right.count =>
        (0 : ComplexSpace (S.left.count + S.right.count)) (Fin.natAdd S.left.count i)) =
        (0 : ComplexSpace S.right.count) from funext fun i => rfl]
    exact S.zero_fast (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
      (formalState S x + t)
      (fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
      hP₀X (hst t ht) hη₀
  -- analyticity of the field at the line points
  have hσ : ∀ t : ℂ, AnalyticAt ℂ
      (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        formalState S x + y (Fin.last (S.left.count + S.right.count)))
      (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) := by
    intro t
    have h1 : AnalyticAt ℂ (fun _ : ComplexSpace (S.left.count + S.right.count + 1) =>
        formalState S x)
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) :=
      analyticAt_const
    have h2 : AnalyticAt ℂ (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        y (Fin.last (S.left.count + S.right.count)))
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) :=
      ((ContinuousLinearMap.proj (Fin.last (S.left.count + S.right.count)) :
        ComplexSpace (S.left.count + S.right.count + 1) →L[ℂ] ℂ)).analyticAt _
    exact AnalyticAt.add
      (f := fun _ : ComplexSpace (S.left.count + S.right.count + 1) => formalState S x)
      (g := fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        y (Fin.last (S.left.count + S.right.count))) h1 h2
  have hanal : ∀ t : ℂ,
      ‖t‖ < S.stateRadius - ‖formalState S x - (S.stateCenter : ℂ)‖ →
      AnalyticAt ℂ (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
          (formalState S x + y (Fin.last (S.left.count + S.right.count))))
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) := by
    intro t ht
    have hEL0 : (fun i : Fin S.left.count =>
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
          (Fin.castAdd 1 (Fin.castAdd S.right.count i))) =
        (0 : ComplexSpace S.left.count) :=
      funext fun i => hfast0 t _
    have hHR0 : (fun i : Fin S.right.count =>
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
          (Fin.castAdd 1 (Fin.natAdd S.left.count i))) =
        (0 : ComplexSpace S.right.count) :=
      funext fun i => hfast0 t _
    have hmem : (Fin.append (Fin.append (Fin.append (Fin.append
        (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
        (fun i : Fin S.left.count =>
          (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
            (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
        (fun i : Fin S.right.count =>
          (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
            (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
        (fun _ : Fin 1 => formalState S x +
          (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ))
            (Fin.last (S.left.count + S.right.count))))
        (fun i : Fin S.ordinaryDimension =>
          x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))) ∈ S.field.domain := by
      rw [hEL0, hHR0, hlast t]
      exact S.larger_room (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
        (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count)
        (formalState S x + t)
        (fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
        hP₀X (by simpa using S.profileRadius_positive)
        (by simpa using S.profileRadius_positive) (hst t ht) hη₀
    have hAc : AnalyticAt ℂ (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
          (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
          (fun i : Fin S.left.count => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
          (fun i : Fin S.right.count => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
          (fun _ : Fin 1 => formalState S x +
            y (Fin.last (S.left.count + S.right.count))))
          (fun i : Fin S.ordinaryDimension =>
            x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))))
        (t • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ)) :=
      AnalyticAt.comp (g := S.field.value)
        (f := fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
          Fin.append (Fin.append (Fin.append (Fin.append
            (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
            (fun i : Fin S.left.count => y (Fin.castAdd 1 (Fin.castAdd S.right.count i))))
            (fun i : Fin S.right.count => y (Fin.castAdd 1 (Fin.natAdd S.left.count i))))
            (fun _ : Fin 1 => formalState S x +
              y (Fin.last (S.left.count + S.right.count))))
            (fun i : Fin S.ordinaryDimension =>
              x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))
        (S.field.analytic _ hmem)
        (analytic_fieldAppend (fun i : Fin S.slow.count => formalProfiles S x (Fin.castAdd 1 i))
          (fun i => Fin.castAdd 1 (Fin.castAdd S.right.count i))
          (fun i => Fin.castAdd 1 (Fin.natAdd S.left.count i))
          (fun y => formalState S x + y (Fin.last (S.left.count + S.right.count)))
          (fun i : Fin S.ordinaryDimension => x (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)))
          (t • (Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ) :
            ComplexSpace (S.left.count + S.right.count + 1))) (hσ t))
    exact hAc
  -- the word of the Taylor coefficient only contains the last index
  have hword : ∀ j ∈ (List.finRange (S.left.count + S.right.count + 1)).flatMap
      (fun i => List.replicate (α i) i),
      j = Fin.last (S.left.count + S.right.count) := by
    intro j hj
    obtain ⟨i, -, hji⟩ := List.mem_flatMap.1 hj
    obtain ⟨hne, hje⟩ := List.mem_replicate.1 hji
    rcases Nat.lt_or_ge (i : ℕ) (S.left.count + S.right.count) with h | h
    · exfalso
      rw [show i = Fin.castAdd 1 ⟨(i : ℕ), h⟩ from rfl] at hne
      rw [hα ⟨(i : ℕ), h⟩] at hne
      exact hne rfl
    · have hil : i = Fin.last (S.left.count + S.right.count) := by
        ext
        rw [Fin.val_last]
        omega
      rw [hje, hil]
  -- assemble
  unfold residualFormalTaylor profileTaylorCoefficient
  rw [show (fun X : ComplexSpace (S.left.count + S.right.count + 1) =>
      (fun y : ComplexSpace (S.left.count + S.right.count + 1 + 0) =>
        residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
          (formalState S x + y (Fin.last (S.left.count + S.right.count))))
      (Fin.append X (0 : ComplexSpace 0))) =
    (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
      residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
        (formalState S x + y (Fin.last (S.left.count + S.right.count)))) from by
    funext X
    have hax : Fin.append X (0 : ComplexSpace 0) = X := by
      funext i
      have h : (i : ℕ) < S.left.count + S.right.count + 1 := by simpa using i.isLt
      rw [show i = Fin.castAdd 0 ⟨(i : ℕ), h⟩ from by ext; simp, Fin.append_left]
      rfl
    rw [hax]]
  rw [show (0 : ComplexSpace (S.left.count + S.right.count + 1)) =
      (0 : ℂ) • Pi.single (Fin.last (S.left.count + S.right.count)) (1 : ℂ) from
    (zero_smul ℂ (Pi.single (Fin.last (S.left.count + S.right.count))
      (1 : ℂ) : ComplexSpace (S.left.count + S.right.count + 1))).symm,
    (jet_line_zero (Fin.last (S.left.count + S.right.count))
      (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        residualFormalFieldValue S x (fun i => y (Fin.castAdd 1 i))
          (formalState S x + y (Fin.last (S.left.count + S.right.count))))
      (S.stateRadius - ‖formalState S x - (S.stateCenter : ℂ)‖) hvanish hanal
      ((List.finRange (S.left.count + S.right.count + 1)).flatMap
        (fun i => List.replicate (α i) i)) hword 0
      (by rw [norm_zero]; linarith)).1, zero_div]

end Hilbert16.AdditiveB
