import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-!
# Residual layer field: `lyValue_real`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels

variable {k r : ℕ}

private theorem complexify_mkArg_aux {m n : ℕ} (u : Space m) (v : Space n) (z : ℝ) :
    complexify (Hilbert16.BoxKernels.mkArg u v z) =
      Hilbert16.BoxKernels.mkArgC (complexify u) (complexify v) (z : ℂ) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [Hilbert16.BoxKernels.mkArg, Hilbert16.BoxKernels.mkArgC, complexify]
  · simp [Hilbert16.BoxKernels.mkArg, Hilbert16.BoxKernels.mkArgC, complexify]

/- Proof sketch. Let `x` be real with `complexify x ∈ lyDomain`. Then `lyAct σ (complexify x)`
is `actionComplexify` of the real triple `((δ, M), τ)`; by `complexActionTimeDomain_real_iff` the
real triple lies in `boundedActionTimeDomain`, and the real end ratio is positive
(`0 < (1 + M)` from `complexActionRatioDomain`, `boundedActionCoordinate_spec`), so it lies in
`boundedActionProfileDomain`. Hence `lyRatio` is real (`complexActionTime_real`) and so are the
start and end profiles (`complexActionStartProfile_real`, `complexActionEndProfile_real`). So
`lyMap a b σ (complexify x)` and `lyMap0 ..` are `complexify` of real vectors (every coordinate
is a product/quotient of real numbers), lie in `G.domain`, and `G.real_values` gives real values;
`lyFactor` is real; the product of real numbers has zero imaginary part. -/
/-- The residual layer field is real at real arguments of its domain. -/
theorem lyValue_real (G : BoundedAnalyticField (k + (r + 1) + 1)) (a b : Fin r → ℚ)
    (σ : Bool) (c : ℝ) (x : Space (1 + r + r + 1 + lyDim k r))
    (hx : (fun j => (x j : ℂ)) ∈ lyDomain G a b σ) :
    (lyValue G a b σ c (fun j => (x j : ℂ))).im = 0 := by
  let w : LyArg k r := fun j => (x j : ℂ)
  let etaR : Space (lyDim k r) := fun j => (lyEta w j).re
  let delta : ℝ := (lyδ w).re
  let M : ℝ := (lyM w).re
  let t : ℝ := (lyT w).re
  let s : ℝ := if σ then t else 1 - t
  let p : (ℝ × ℝ) × ℝ := ((delta, M), s)
  have hdeltaIm : (lyδ w).im = 0 := by
    simp [lyδ, lyEta, Hilbert16.BoxKernels.argProfC, w]
  have hdelta : lyδ w = (delta : ℂ) := by
    apply Complex.ext <;> simp [delta, hdeltaIm]
  have hM : lyM w = (M : ℂ) := by
    simp [M, lyM, lyEta, w, complexify]
  have ht : lyT w = (t : ℂ) := by
    simp [t, lyT, w, complexify]
  have hs : innerTime σ (lyT w) = (s : ℂ) := by
    cases σ <;> simp [innerTime, s, ht]
  have hact : lyAct σ w = Hilbert16.TerminalModels.actionComplexify p := by
    apply Prod.ext
    · apply Prod.ext <;> simp [lyAct, Hilbert16.TerminalModels.actionComplexify, p, hdelta, hM]
    · simp [lyAct, Hilbert16.TerminalModels.actionComplexify, p, hs]
  rcases hx with ⟨hprof, hδnorm, hfactnorm, hmap, hmap0⟩
  have htimeC : lyAct σ w ∈ Hilbert16.TerminalModels.complexActionTimeDomain := hprof.1.1
  have htime : p ∈ Hilbert16.TerminalModels.boundedActionTimeDomain := by
    apply (Hilbert16.TerminalModels.complexActionTimeDomain_real_iff p).1
    rw [← hact]
    exact htimeC
  have hMposC : 0 < (1 + (lyAct σ w).1.2).re := hprof.1.2
  have hMpos : 0 < 1 + M := by
    rw [hact] at hMposC
    simpa [Hilbert16.TerminalModels.actionComplexify] using hMposC
  have hprofile : p ∈ Hilbert16.TerminalModels.boundedActionProfileDomain := ⟨htime, hMpos⟩
  have hstart (q : ℝ) :
      Hilbert16.TerminalModels.complexActionStartProfile q (lyAct σ w) =
        (Hilbert16.TerminalModels.boundedActionStartProfile q p : ℂ) := by
    rw [hact]
    exact Hilbert16.TerminalModels.complexActionStartProfile_real q p htime
  have hend (q : ℝ) :
      Hilbert16.TerminalModels.complexActionEndProfile q (lyAct σ w) =
        (Hilbert16.TerminalModels.boundedActionEndProfile q p : ℂ) := by
    rw [hact]
    exact Hilbert16.TerminalModels.complexActionEndProfile_real q p hprofile
  let yTime : ℝ := Hilbert16.TerminalModels.boundedActionTime p.1 p.2
  have hratio : lyRatio σ w = (yTime : ℂ) := by
    unfold lyRatio
    rw [hact, Hilbert16.TerminalModels.complexActionTime_real p htime]
  have hfactor : lyFactor σ w = ((yTime / (yTime + delta) : ℝ) : ℂ) := by
    simp [lyFactor, hratio, hdelta, yTime, Complex.ofReal_div, Complex.ofReal_add]

  let ordinary : Space k := Hilbert16.BoxKernels.argOrd etaR
  let pure : Space r := fun j => (lyY w j).re
  let left : Fin r → ℝ := fun j =>
    if σ then Hilbert16.TerminalModels.boundedActionStartProfile (a j) p
    else Hilbert16.TerminalModels.boundedActionEndProfile (a j) p
  let right : Fin r → ℝ := fun j =>
    if σ then Hilbert16.TerminalModels.boundedActionEndProfile (a j) p
    else Hilbert16.TerminalModels.boundedActionStartProfile (a j) p
  let eR : Space r := fun j => (lyE w j).re
  let hR : Space r := fun j => (lyH w j).re
  let zR : ℝ := (lyZ w).re
  let slotsR : Space (r + 1) := Fin.snoc (fun j =>
    if b j = 0 then pure j * Hilbert16.TerminalModels.boundedActionStartProfile (a j) p
    else eR j * left j + hR j * right j) (delta / yTime)
  let slots0R : Space (r + 1) := Fin.snoc (fun j =>
    if b j = 0 then pure j * Hilbert16.TerminalModels.boundedActionStartProfile (a j) p
    else 0) (delta / yTime)
  have hOrd : lyO w = complexify ordinary := by
    funext i
    simp [ordinary, lyO, lyEta, etaR, Hilbert16.BoxKernels.argOrdC,
      Hilbert16.BoxKernels.argOrd, w, complexify]
  have hPure : lyY w = complexify pure := by
    funext j
    simp [pure, lyY, lyEta, etaR, Hilbert16.BoxKernels.argProfC, w, complexify]
  have hE : lyE w = complexify eR := by
    funext j
    simp [eR, lyE, w, complexify]
  have hH : lyH w = complexify hR := by
    funext j
    simp [hR, lyH, w, complexify]
  have hZ : lyZ w = (zR : ℂ) := by
    simp [zR, lyZ, w, complexify]
  have hleft (j : Fin r) : lyLeftPow σ (a j) w = (left j : ℂ) := by
    cases σ <;> simp [lyLeftPow, left, hstart, hend]
  have hright (j : Fin r) : lyRightPow σ (a j) w = (right j : ℂ) := by
    cases σ <;> simp [lyRightPow, right, hstart, hend]
  have hslots : lySlots a b σ w = complexify slotsR := by
    funext i
    induction i using Fin.lastCases with
    | last =>
        simp [lySlots, slotsR, complexify, hdelta, hratio]
    | cast j =>
        by_cases hb : b j = 0
        · simp [lySlots, slotsR, complexify, hPure, hE, hH, hstart, hleft, hright, hb]
        · simp [lySlots, slotsR, complexify, hPure, hE, hH, hstart, hleft, hright, hb]
  have hslots0 : lySlots0 a b σ w = complexify slots0R := by
    funext i
    induction i using Fin.lastCases with
    | last =>
        simp [lySlots0, slots0R, complexify, hdelta, hratio]
    | cast j =>
        by_cases hb : b j = 0
        · simp [lySlots0, slots0R, complexify, hPure, hstart, hb]
        · simp [lySlots0, slots0R, complexify, hPure, hstart, hb]
  let realMap : Space (k + (r + 1) + 1) :=
    Hilbert16.BoxKernels.mkArg ordinary slotsR zR
  let realMap0 : Space (k + (r + 1) + 1) :=
    Hilbert16.BoxKernels.mkArg ordinary slots0R zR
  have hmapEq : lyMap a b σ w = complexify realMap := by
    unfold lyMap
    rw [hOrd, hslots, hZ]
    simpa only [realMap] using (complexify_mkArg_aux ordinary slotsR zR).symm
  have hmap0Eq : lyMap0 a b σ w = complexify realMap0 := by
    unfold lyMap0
    rw [hOrd, hslots0, hZ]
    simpa only [realMap0] using (complexify_mkArg_aux ordinary slots0R zR).symm
  have hG : (G.value (lyMap a b σ w)).im = 0 := by
    have hdomEq := congrArg (fun z => z ∈ G.domain) hmapEq
    have h := G.real_values realMap (hdomEq.mp hmap)
    exact (congrArg (fun z => (G.value z).im) hmapEq).trans h
  have hG0 : (G.value (lyMap0 a b σ w)).im = 0 := by
    have hdomEq := congrArg (fun z => z ∈ G.domain) hmap0Eq
    have h := G.real_values realMap0 (hdomEq.mp hmap0)
    exact (congrArg (fun z => (G.value z).im) hmap0Eq).trans h
  have hGreal : G.value (lyMap a b σ w) = ((G.value (lyMap a b σ w)).re : ℂ) := by
    apply Complex.ext <;> simp [hG]
  have hG0real : G.value (lyMap0 a b σ w) = ((G.value (lyMap0 a b σ w)).re : ℂ) := by
    apply Complex.ext <;> simp [hG0]
  unfold lyValue
  rw [hfactor, hGreal, hG0real]
  have hrepr : (c : ℂ) * ((yTime / (yTime + delta) : ℝ) : ℂ) *
      (((G.value (lyMap a b σ w)).re : ℂ) -
        ((G.value (lyMap0 a b σ w)).re : ℂ)) =
      ((c * (yTime / (yTime + delta)) *
        ((G.value (lyMap a b σ w)).re -
          (G.value (lyMap0 a b σ w)).re) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  rw [hrepr]
  exact Complex.ofReal_im _

end Hilbert16.PowerAnnuli
