import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClipping
import Hilbert16.PackageProofs.HolomorphicProxies.Top.RootClosure
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
/-!
A corrected barrier on the closed region between inward side graphs
extends to a defining function on every original clipped room. The old
defining function supplies positivity and approximation outside that
region; no continuity of the error modulus is required.
Source: §3, lines 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.PackageProofs.HolomorphicProxies

/-- The closed real and lateral inequalities associated with inward sides. -/
def closedInwardGraph (start : ℝ) (side : Bool → ℝ → ℝ) : Set ℂ :=
  {z | start ≤ z.re ∧ ∀ sign, signedHeight sign z ≤ side sign z.re}

/-- Continuous inward sides give a closed graph envelope. -/
theorem isClosed_closedInwardGraph (start : ℝ) (side : Bool → ℝ → ℝ)
    (hcontinuous : ∀ sign, Continuous (side sign)) : IsClosed (closedInwardGraph start side) := by
  have hsides : IsClosed {z : ℂ | ∀ sign, signedHeight sign z ≤ side sign z.re} := by
    have heq : {z : ℂ | ∀ sign, signedHeight sign z ≤ side sign z.re} =
        ⋂ sign : Bool, {z : ℂ | signedHeight sign z ≤ side sign z.re} := by
      ext z
      simp only [mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun sign => isClosed_le
      (show Continuous (signedHeight sign) from continuous_const.mul Complex.continuous_im)
      ((hcontinuous sign).comp Complex.continuous_re)
  exact (isClosed_le continuous_const Complex.continuous_re).inter hsides

/-- The closed envelope contains the entire complex closure of the open
region between the two inward sides. -/
theorem closure_inward_graph_subset_closedInwardGraph (start : ℝ)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign)) :
    closure {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re} ⊆
      closedInwardGraph start side := by
  apply closure_minimal _ (isClosed_closedInwardGraph start side hcontinuous)
  exact fun _ hz => ⟨hz.1.le, fun sign => (hz.2 sign).le⟩

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Clipping the first room prevents its negative heights from passing
beyond the opposite inward side. -/
theorem mem_side_graph_of_firstBand_clippedRoom_below (geometry : AngularGeometry P)
    {p : Fin m} (hp : p.val = 0) {start : ℝ} (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ)
    (hside : ∀ sign u, start < u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    {sign : Bool} {z : ℂ} (hz : z ∈ (rootClippedRoom geometry sign p).domain)
    (hlate : start < z.re) (hbelow : signedHeight sign z < side sign z.re) :
    z ∈ {w : ℂ | start < w.re ∧ ∀ s, signedHeight s w < side s w.re} := by
  have hu : (geometry.room (!sign) p).start < z.re := by
    rw [geometry.common_start]
    exact hstart.trans_lt hlate
  have hgood := ((geometry.room (!sign) p).collar_small z.re hu).1
  have hlower := hz.2.1
  change (if p.val = 0 then max _ _ else _) < signedHeight sign z at hlower
  rw [ite_eq_left hp] at hlower
  have hmax := (le_max_right ((geometry.room sign p).lower z.re)
    (-(geometry.room (!sign) p).good z.re / 4)).trans_lt hlower
  have hnot : signedHeight (!sign) z = -signedHeight sign z := by
    cases sign <;> simp [signedHeight, lateralSign]
  have hopposite : signedHeight (!sign) z < side (!sign) z.re := by
    rw [hnot]
    linarith [(hside (!sign) z.re hlate).1]
  refine ⟨hlate, ?_⟩
  intro s
  by_cases hs : s = sign
  · simpa only [hs] using hbelow
  · have hsnot : s = !sign := by
      cases sign <;> cases s
      · exact (hs rfl).elim
      · rfl
      · rfl
      · exact (hs rfl).elim
    rw [hsnot]
    exact hopposite

/-- Use the corrected barrier on the closed inward region, retaining the
original defining function elsewhere in each lateral determination. -/
noncomputable def inwardBarrierExtension (geometry : AngularGeometry P) (p : Fin m)
    (start : ℝ) (side : Bool → ℝ → ℝ) (barrier : ℂ → ℂ) (sign : Bool) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ closedInwardGraph start side then barrier z else geometry.sideDefining sign p z

/-- The extension equals the corrected barrier on the whole closed envelope. -/
theorem inwardBarrierExtension_eqOn_closedInwardGraph (geometry : AngularGeometry P)
    (p : Fin m) (start : ℝ) (side : Bool → ℝ → ℝ) (barrier : ℂ → ℂ) (sign : Bool) :
    EqOn (inwardBarrierExtension geometry p start side barrier sign) barrier
      (closedInwardGraph start side) := by
  intro z hz
  simp only [inwardBarrierExtension, ite_eq_left hz]

/-- Closed-envelope extension supplies the complete analytic defining
clauses on the clipped original room: both side zeros, uniform raw
approximation, positivity below the new side, and exact closure agreement. -/
theorem inwardBarrierExtension_defining_data (geometry : AngularGeometry P)
    (p : Fin m) (hp : p.val = 0) {start : ℝ} (hstart : geometry.commonStart ≤ start)
    (side : Bool → ℝ → ℝ) (hcontinuous : ∀ sign, Continuous (side sign))
    (hside : ∀ sign u, start ≤ u →
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u))
    (barrier : ℂ → ℂ) (error : VanishingModulus)
    (hzero : ∀ sign u, start < u → (barrier (atHeight sign u (side sign u))).re = 0)
    (hpositive : ∀ z ∈ {w : ℂ | start < w.re ∧
      ∀ sign, signedHeight sign w < side sign w.re}, 0 < (barrier z).re)
    (hraw : ∀ sign z, z ∈ (rootClippedRoom geometry sign p).domain → start < z.re →
      z ∈ coupledDomain (rootClippedGeometry geometry) sign p →
      ‖barrier z - (geometry.determination sign p).barrier p
        geometry.sideWeight geometry.sidePower z‖ ≤ error.value z.re) :
    (∀ sign u, start < u →
      (inwardBarrierExtension geometry p start side barrier sign
        (atHeight sign u (side sign u))).re = 0) ∧
    (∀ sign z, z ∈ (rootClippedRoom geometry sign p).domain → start < z.re →
      ‖inwardBarrierExtension geometry p start side barrier sign z -
        (geometry.determination sign p).barrier p geometry.sideWeight geometry.sidePower z‖ ≤
          geometry.error.value z.re + error.value z.re) ∧
    (∀ sign z, z ∈ (rootClippedRoom geometry sign p).domain → start < z.re →
      signedHeight sign z < side sign z.re →
      0 < (inwardBarrierExtension geometry p start side barrier sign z).re) ∧
    ∀ sign, EqOn (inwardBarrierExtension geometry p start side barrier sign) barrier
      (closure {z : ℂ | start < z.re ∧ ∀ s, signedHeight s z < side s z.re}) := by
  have hsidePositive (sign : Bool) (u : ℝ) (hu : start < u) : 0 < side sign u := by
    have hroom : (geometry.room sign p).start < u := by
      rw [geometry.common_start]
      exact hstart.trans_lt hu
    exact ((geometry.room sign p).collar_small u hroom).1.trans (hside sign u hu.le).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign u hu
    have hmem : atHeight sign u (side sign u) ∈ closedInwardGraph start side := by
      refine ⟨by simpa only [atHeight_re] using hu.le, ?_⟩
      intro s
      by_cases hs : s = sign
      · subst s
        simp only [signedHeight_atHeight, atHeight_re, le_refl]
      · have hnot : s = !sign := by
          cases sign <;> cases s
          · exact (hs rfl).elim
          · rfl
          · rfl
          · exact (hs rfl).elim
        have hop : signedHeight (!sign) (atHeight sign u (side sign u)) = -side sign u := by
          cases sign <;> simp [signedHeight, atHeight, lateralSign]
        rw [hnot, hop, atHeight_re]
        linarith only [hsidePositive sign u hu, hsidePositive (!sign) u hu]
    rw [inwardBarrierExtension_eqOn_closedInwardGraph geometry p start side barrier sign hmem]
    exact hzero sign u hu
  · intro sign z hz hlate
    by_cases hmem : z ∈ closedInwardGraph start side
    · rw [inwardBarrierExtension_eqOn_closedInwardGraph geometry p start side barrier sign hmem]
      have hd : z ∈ coupledDomain (rootClippedGeometry geometry) sign p := by
        refine ⟨p, le_rfl, hz, ?_⟩
        simp only [lt_self_iff_false, ite_false]
        change signedHeight sign z < (geometry.room sign p).side z.re
        exact (hmem.2 sign).trans_lt (hside sign z.re hlate.le).2
      exact (hraw sign z hz hlate hd).trans
        (le_add_of_nonneg_left (geometry.error.nonnegative z.re))
    · simp only [inwardBarrierExtension, ite_eq_right hmem]
      exact (geometry.side_approximation sign p z
        (rootClippedRoom_domain_subset geometry sign p hz)).trans
          (le_add_of_nonneg_right (error.nonnegative z.re))
  · intro sign z hz hlate hbelow
    by_cases hmem : z ∈ closedInwardGraph start side
    · rw [inwardBarrierExtension_eqOn_closedInwardGraph geometry p start side barrier sign hmem]
      apply hpositive z
      exact mem_side_graph_of_firstBand_clippedRoom_below geometry hp hstart side
        (fun s u hu => hside s u hu.le) hz hlate hbelow
    · simp only [inwardBarrierExtension, ite_eq_right hmem]
      exact geometry.inward_positive sign p z
        (rootClippedRoom_domain_subset geometry sign p hz)
        (hbelow.trans (hside sign z.re hlate.le).2)
  · intro sign z hz
    exact inwardBarrierExtension_eqOn_closedInwardGraph geometry p start side barrier sign
      (closure_inward_graph_subset_closedInwardGraph start side hcontinuous hz)


end Hilbert16.PackageProofs.HolomorphicProxies
