import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedField
import Hilbert16.TerminalModels.HolomorphicStableRoom
import Hilbert16.TerminalModels.StableRealField
/-! # A bounded independent room for the rectified layer field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.ComplexExtension

theorem layerRectifiedCenter_real (S : LayerSpec) (η : Space S.ordinaryDimension) :
    complexify (layerRectifiedCenter S η) =
      Fin.append (Fin.append 0 0) (layerRectifiedParameter (complexify η) (0 : ℂ)) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [layerRectifiedCenter, complexify]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [layerRectifiedCenter, layerRectifiedParameter, complexify]

theorem layerRectifiedPack_slow (S : LayerSpec) (t y : ℂ)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count)
    (α : ComplexSpace (S.ordinaryDimension + 1)) :
    layerRectifiedPack S t y E H α = complexSlowArgument (Fin.append (Fin.append E H) α) t y := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · fin_cases j <;> rfl
  · simp only [layerRectifiedPack, complexSlowArgument, Fin.append_right]

structure LayerRectifiedFieldRoom (S : LayerSpec) (η : Space S.ordinaryDimension)
    (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
    (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) where
  field : BoundedAnalyticField (2 + LayerRectifiedParameters S)
  value : field.value = layerRectifiedValue S V
  source_domain : field.domain ⊆ layerRectifiedDomain S W V
  radius : ℝ
  radius_positive : 0 < radius
  room : ∀ (t y : ℂ) (ξ : ComplexSpace (LayerRectifiedParameters S)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) → ‖y‖ < radius →
    ‖ξ - complexify (layerRectifiedCenter S η)‖ < radius →
      complexSlowArgument ξ t y ∈ field.domain

/-- The actual holomorphic base flow produces a bounded residual field
and one product room before any cut length or numerical kernel room.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
theorem layer_rectified_field_room_exists (S : LayerSpec) (η : Space S.ordinaryDimension)
    (hη : ‖η - S.base.parameterCenter‖ < S.base.parameterRadius)
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))} (hW : IsOpen W)
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (hV : AnalyticOnNhd ℂ V W)
    (hline : ∀ s ∈ Icc (0 : ℝ) 1,
      realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 η))) ∈ W)
    (hreal : ∀ x : Space (S.ordinaryDimension + 3), complexify x ∈ W → (V (complexify x)).im = 0)
    (hbound : ∀ x ∈ W, ‖V x‖ < S.base.stateBound)
    (hregular : ∀ x ∈ W, fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0) :
    Nonempty (LayerRectifiedFieldRoom S η W V) := by
  have hbase (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      complexSlowArgument (complexify (layerRectifiedCenter S η)) (s : ℂ) 0 ∈
        layerRectifiedDomain S W V := by
    let α := layerRectifiedParameter (complexify η) (0 : ℂ)
    let x := layerRectifiedPack S (s : ℂ) 0 0 0 α
    have hx : x = complexSlowArgument (complexify (layerRectifiedCenter S η)) (s : ℂ) 0 := by
      rw [layerRectifiedCenter_real]
      exact layerRectifiedPack_slow S _ _ _ _ _
    have hc : realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 η))) =
        Fin.cons (s : ℂ) (Fin.cons 0 (Fin.cons 0 (complexify η))) := by
      ext j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j) j <;> rfl
    have hflow : layerRectifiedFlowPoint S x ∈ W := by
      simpa only [x, layerRectifiedFlowPoint_pack, α, layerRectifiedParameter, hc] using hline s hs
    have harg : layerRectifiedArgument S V x ∈ S.field.domain := by
      have hz : ‖V (layerRectifiedFlowPoint S x) + (S.base.stateCenter : ℂ) -
          (S.base.stateCenter : ℂ)‖ < S.base.stateBound := by
        simpa only [add_sub_cancel_right] using hbound _ hflow
      have hηc : ‖complexify η - complexify S.base.parameterCenter‖ < S.base.parameterRadius := by
        rwa [Hilbert16.TerminalModels.norm_complexify_sub]
      have hm := S.larger_room (s : ℂ) (V (layerRectifiedFlowPoint S x) + (S.base.stateCenter : ℂ))
        0 0 (complexify η) ⟨s, hs, by simpa using S.base.stateSlack_positive⟩
        (by simpa using S.profileRadius_positive) (by simpa using S.profileRadius_positive) hz hηc
      simpa only [x, layerRectifiedArgument_zero, layerRectifiedFlowPoint_pack, α,
        layerRectifiedParameter, Fin.cons_zero, Fin.cons_succ, mul_zero, sub_zero, one_mul, zero_add] using hm
    exact hx ▸ ⟨hflow, harg⟩
  obtain ⟨b, ρ, hb, hsub, hρ, hroom⟩ := holomorphic_stable_room
    (layerRectifiedCenter S η) (layerRectifiedDomain S W V) (layerRectifiedDomain_open S hW hV)
    (layerRectifiedValue S V) (layerRectifiedValue_analytic S hV hregular)
    (layerRectifiedValue_real S hW hV hreal) hbase
  exact ⟨⟨b, hb, hsub, ρ, hρ, hroom⟩⟩

end Hilbert16.RawPackets
