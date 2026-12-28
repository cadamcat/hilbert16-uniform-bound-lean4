import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LayerSpec
import Hilbert16.BoxKernels.PowerNozero.SpecCover
import Hilbert16.PowerAnnuli.Long.LongLayer
import Hilbert16.PowerAnnuli.Long.LongTerminal
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# Finite families of long layer rooms

Finitely many realized centers carry, for both orientations, long layer specs
with library rooms whose input and parameter boxes cover the compact set of
realized centers. A long layer point whose rate, amplitudes, input and
ordinary block satisfy the five room conditions is admitted.
Source: 10-terminal.tex:179-194, 430-468.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.BoxKernels Set Filter Metric
open scoped Topology

variable {r k : ℕ}

theorem continuous_center_append :
    Continuous (fun c : ℝ × Space k × Space r => (Fin.append c.2.1 c.2.2 : Space (k + r))) := by
  apply continuous_pi
  intro idx
  refine Fin.addCases (fun l => ?_) (fun j => ?_) idx
  · simp only [Fin.append_left]
    exact (continuous_apply l).comp (continuous_fst.comp continuous_snd)
  · simp only [Fin.append_right]
    exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)

/-- A finite family of long layer rooms over the realized centers. -/
structure LongFamily (W : LongRoom r k) where
  count : ℕ
  c : Fin count → ℝ × Space k × Space r
  hc : ∀ q, c q ∈ W.centerSet
  M : ∀ q σ, LayerRoom (W.layerAt (sgnB σ) (c q) (hc q)).spec
  thr_pos : ∀ q σ, 0 < (M q σ).thr
  lib : ∀ q σ, RetestablePrimitiveLibrary
    (.layer (W.layerAt (sgnB σ) (c q) (hc q)).spec ((M q σ).certificate (thr_pos q σ)))
  cover : ∀ c' ∈ W.centerSet, ∃ q, ∀ σ, |c'.1 - (c q).1| < (M q σ).inRad ∧
    ‖(Fin.append c'.2.1 c'.2.2 : Space (k + r)) - Fin.append (c q).2.1 (c q).2.2‖ < (M q σ).pSlack

theorem exists_longFamily (W : LongRoom r k) : Nonempty (LongFamily W) := by
  classical
  have hroom := fun (c : ℝ × Space k × Space r) (hc : c ∈ W.centerSet) (σ : Bool) =>
    exists_room_lib (W.layerAt (sgnB σ) c hc)
  choose M hthr _ hlib using hroom
  set U : ∀ c ∈ W.centerSet, Set (ℝ × Space k × Space r) := fun c hc =>
    {c' | ∀ σ, |c'.1 - c.1| < (M c hc σ).inRad ∧
      ‖(Fin.append c'.2.1 c'.2.2 : Space (k + r)) - Fin.append c.2.1 c.2.2‖ < (M c hc σ).pSlack}
    with hU
  have hUn : ∀ c (hc : c ∈ W.centerSet), U c hc ∈ 𝓝 c := by
    intro c hc
    have h1 : ∀ σ, {c' : ℝ × Space k × Space r | |c'.1 - c.1| < (M c hc σ).inRad ∧
        ‖(Fin.append c'.2.1 c'.2.2 : Space (k + r)) - Fin.append c.2.1 c.2.2‖ <
          (M c hc σ).pSlack} ∈ 𝓝 c := by
      intro σ
      refine IsOpen.mem_nhds ?_ ⟨by simpa using (M c hc σ).inRad_pos,
        by simpa using (M c hc σ).pSlack_pos⟩
      exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt ((continuous_center_append.sub continuous_const).norm) continuous_const)
    have : U c hc = ⋂ σ, {c' : ℝ × Space k × Space r | |c'.1 - c.1| < (M c hc σ).inRad ∧
        ‖(Fin.append c'.2.1 c'.2.2 : Space (k + r)) - Fin.append c.2.1 c.2.2‖ <
          (M c hc σ).pSlack} := by
      ext c'; simp [hU]
    rw [this]
    exact Filter.iInter_mem.mpr h1
  obtain ⟨t, ht⟩ := (W.centerSet_isCompact).elim_nhds_subcover' U hUn
  set e := t.equivFin
  refine ⟨{
    count := t.card
    c := fun q => (e.symm q).1.1
    hc := fun q => (e.symm q).1.2
    M := fun q σ => M _ (e.symm q).1.2 σ
    thr_pos := fun q σ => hthr _ (e.symm q).1.2 σ
    lib := fun q σ => Classical.choice (hlib _ (e.symm q).1.2 σ)
    cover := fun c hc => ?_ }⟩
  obtain ⟨x, hxt, hcx⟩ := mem_iUnion₂.mp (ht hc)
  refine ⟨e ⟨x, hxt⟩, fun σ => ?_⟩
  generalize hy : e.symm (e ⟨x, hxt⟩) = y
  rw [Equiv.symm_apply_apply] at hy
  subst hy
  exact hcx σ

/-- The five room conditions admit a long layer point. -/
theorem longPoint_mem_domain (L : BoxLayerData r (k + r)) (M : LayerRoom L.spec)
    (aq : Fin r → ℚ) (e : ℝ) (β : Fin r → ℝ) (D σ B : ℝ) (χ : Space r) (O : Space k)
    (l₁ l₂ v y₁ : ℝ) (hrate : M.thr < (σ * (l₂ - l₁)) / D)
    (hl : ‖(fun i => if σ * (lmRate aq i : ℝ) < 0 then lmVal aq e β B χ l₁ v i else 0 :
      Space (r + 1))‖ < M.amp)
    (hr : ‖(fun i => if σ * (lmRate aq i : ℝ) < 0 then 0 else lmVal aq e β B χ l₂ v i :
      Space (r + 1))‖ < M.amp)
    (hz : |y₁ - L.stateCenter| < M.inRad)
    (hp : ‖(Fin.append O (lmConst aq β χ v) : Space (k + r)) - L.parameterCenter‖ < M.pSlack) :
    longPoint L aq e β D σ B χ O l₁ l₂ v y₁ ∈ M.domain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show M.thr < layerRate _ _ _ _
    erw [longPoint_rate]; exact hrate
  · show ‖layerLeft _ _ _ _‖ < M.amp
    erw [longPoint_left]; exact hl
  · show ‖layerRight _ _ _ _‖ < M.amp
    erw [longPoint_right]; exact hr
  · show |layerInput _ _ _ _ - L.spec.base.stateCenter| < M.inRad
    erw [longPoint_input]; exact hz
  · show ‖layerParam _ _ _ _ - L.spec.base.parameterCenter‖ < M.pSlack
    erw [longPoint_param]; exact hp

#print axioms exists_longFamily
#print axioms longPoint_mem_domain

end Hilbert16.PowerAnnuli
