import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.BoxKernels.ZeroNozero.ZLayerSpec
import Hilbert16.BoxKernels.ZeroNozero.ZMainPath
import Hilbert16.BoxKernels.ZeroNozero.ZSpecCover
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-!
# Finite families of small-base library rooms over the compact centers

Finitely many extended centers carry zero-exponent layer specs with
small-base library rooms whose input and parameter boxes cover the compact
set of extended centers.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-- A finite family of small-base library rooms over the extended centers. -/
structure ZLongFamily where
  count : ℕ
  L : Fin count → ZLayerData N.profiles.count N.factor.ordinaryCount
  M : ∀ q, BaseRoom (L q).spec
  thr_pos : ∀ q, 0 < (M q).thr
  lib : ∀ q, RetestablePrimitiveLibrary (.layer (L q).spec ((M q).certificate (thr_pos q)))
  κ_eq : ∀ q, (L q).κ = (monoDen N : ℝ)
  factor_eq : ∀ q, (L q).factor = N.factor.field
  weight_eq : ∀ q, (L q).weight = zWeight N
  cover : ∀ c ∈ zCenterSet N (zβ N), ∃ q, |c.1 - (L q).stateCenter| < (M q).inRad ∧
    ‖c.2 - (L q).parameterCenter‖ < (M q).pSlack

theorem exists_zLongFamily (hX : ∀ j, ‖centerX N j‖ < 3 / 2 * N.factor.radius) :
    Nonempty (ZLongFamily N) := by
  classical
  have hroom := fun (c : ℝ × Space (N.factor.ordinaryCount + 2))
      (hc : c ∈ zCenterSet N (zβ N)) =>
    exists_zroom_lib (zLayerAt N c hc hX) (zLayerAt_small N c hc hX)
  choose M hthr _ hlib using hroom
  set U : ∀ c ∈ zCenterSet N (zβ N), Set (ℝ × Space (N.factor.ordinaryCount + 2)) :=
    fun c hc => {c' | |c'.1 - c.1| < (M c hc).inRad ∧ ‖c'.2 - c.2‖ < (M c hc).pSlack} with hU
  have hUn : ∀ c (hc : c ∈ zCenterSet N (zβ N)), U c hc ∈ 𝓝 c := by
    intro c hc
    refine IsOpen.mem_nhds ?_ ⟨by simpa using (M c hc).inRad_pos,
      by simpa using (M c hc).pSlack_pos⟩
    exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt ((continuous_snd.sub continuous_const).norm) continuous_const)
  obtain ⟨t, ht⟩ := (zCenterSet_isCompact N (zβ N)).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    L := fun q => zLayerAt N (e.symm q).1.1 (e.symm q).1.2 hX
    M := fun q => M _ (e.symm q).1.2
    thr_pos := fun q => hthr _ (e.symm q).1.2
    lib := fun q => Classical.choice (hlib _ (e.symm q).1.2)
    κ_eq := fun q => rfl
    factor_eq := fun q => rfl
    weight_eq := fun q => rfl
    cover := fun c hc => ?_ }⟩
  obtain ⟨x, hxt, hcx⟩ := mem_iUnion₂.mp (ht hc)
  refine ⟨e ⟨x, hxt⟩, ?_⟩
  generalize hy : e.symm (e ⟨x, hxt⟩) = y
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  exact hcx

/-- Membership of a zero-exponent main point in a small-base room from its five
admission conditions. -/
theorem zMainPoint_mem_domain (L : ZLayerData N.profiles.count N.factor.ordinaryCount)
    (M : BaseRoom L.spec) (D σ : ℝ) (p : Space a) (τ₁ z₁ τ₂ : ℝ)
    (hrate : M.thr < σ * (Real.log τ₂ - Real.log τ₁) / D)
    (hl : ‖leftAmp0 N σ p τ₁‖ < M.amp) (hr : ‖rightAmp0 N σ p τ₂‖ < M.amp)
    (hz : |z₁ - L.stateCenter| < M.inRad)
    (hp : ‖zPar N σ p τ₁ τ₂ - L.parameterCenter‖ < M.pSlack) :
    zMainPoint N L D σ p τ₁ z₁ τ₂ ∈ M.domain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show M.thr < layerRate _ _ _ _
    erw [zMainPoint_rate]; exact hrate
  · show ‖layerLeft _ _ _ _‖ < M.amp
    erw [zMainPoint_left]; exact hl
  · show ‖layerRight _ _ _ _‖ < M.amp
    erw [zMainPoint_right]; exact hr
  · show |layerInput _ _ _ _ - L.spec.base.stateCenter| < M.inRad
    erw [zMainPoint_input]; exact hz
  · show ‖layerParam _ _ _ _ - L.spec.base.parameterCenter‖ < M.pSlack
    erw [zMainPoint_param]; exact hp

#print axioms exists_zLongFamily
#print axioms zMainPoint_mem_domain

end Hilbert16.BoxKernels
