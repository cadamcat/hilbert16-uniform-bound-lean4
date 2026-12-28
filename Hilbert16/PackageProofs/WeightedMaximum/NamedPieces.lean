import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
/-!
The strict named interiors and collars cover the coupled domain away from
finitely many boundary heights. Vertical continuity transfers inequalities
across those heights without regularity assumptions on real-coordinate
error moduli. This is used in the proxy branch estimates of §3, lines 321–433.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.PackageProofs.WeightedMaximum

/-- Every coupled point away from the two edges of each retained collar
belongs to one of the strict named pieces. -/
theorem coupledDomain_cover_away_endpoints {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ coupledDomain geometry sign p)
    (hne : ∀ j : Fin m, j < p →
      signedHeight sign z ≠ (geometry.room sign j).good z.re - (geometry.room sign j).collarWidth z.re ∧
      signedHeight sign z ≠ (geometry.room sign j).good z.re + (geometry.room sign j).collarWidth z.re) :
    (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ (geometry.room sign j).collar := by
  obtain ⟨j, hjp, hband, hstop⟩ := hz
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  by_cases hprev : ∀ h : 0 < j.val,
      (geometry.room sign ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).good z.re +
        (geometry.room sign ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩).collarWidth z.re < signedHeight sign z
  · by_cases hj : j < p
    · have hupper : signedHeight sign z < (geometry.room sign j).good z.re +
          (geometry.room sign j).collarWidth z.re := by simpa only [hj, ite_true] using hstop
      by_cases hlower : signedHeight sign z < (geometry.room sign j).good z.re -
          (geometry.room sign j).collarWidth z.re
      · exact Or.inl ⟨j, hjp, hband, hprev, fun _ => hlower⟩
      · have hstrict : (geometry.room sign j).good z.re -
            (geometry.room sign j).collarWidth z.re < signedHeight sign z := by
          rcases lt_or_eq_of_le (le_of_not_gt hlower) with h | h
          · exact h
          · exact ((hne j hj).1 h.symm).elim
        exact Or.inr ⟨j, hj, hband, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · exact Or.inl ⟨j, hjp, hband, hprev, fun h => (hj h).elim⟩
  · obtain ⟨hpos, hnot⟩ := not_forall.mp hprev
    let prev : Fin m := ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hprevj : prev < j := by change j.val - 1 < j.val; omega
    have hprevp : prev < p := hprevj.trans_le hjp
    have hboundary := geometry.entering_boundary sign j hpos z.re hstart
    have hlower : (geometry.room sign prev).good z.re -
        (geometry.room sign prev).collarWidth z.re < signedHeight sign z := by
      have hlow := hband.2.1
      rw [hboundary] at hlow
      exact hlow
    have hupper : signedHeight sign z < (geometry.room sign prev).good z.re +
        (geometry.room sign prev).collarWidth z.re := by
      rcases lt_or_eq_of_le (le_of_not_gt hnot) with h | h
      · exact h
      · exact ((hne prev hprevp).2 h).elim
    have hprevstart : (geometry.room sign prev).start < z.re := by
      rw [geometry.common_start]; exact hstart
    have horder := (geometry.room sign prev).ordered z.re hprevstart
    have hside := (geometry.room sign prev).side_positive z.re hprevstart
    have hprevBand : z ∈ (geometry.room sign prev).domain :=
      ⟨hprevstart, by linarith [horder.1], by linarith [horder.2.1, horder.2.2]⟩
    exact Or.inr ⟨prev, hprevp, hprevBand, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- A lower bound away from finitely many imaginary heights extends to
all points of an open set, using continuity on each fixed vertical line. -/
theorem le_of_vertical_compl_finite {U : Set ℂ} {f : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hU : IsOpen U) (hf : ContinuousOn f U) (hz : z ∈ U)
    (S : Set ℝ) (hS : S.Finite)
    (hbound : ∀ w ∈ U, w.re = z.re → w.im ∉ S → c ≤ f w) : c ≤ f z := by
  let line : ℝ → ℂ := fun v => ⟨z.re, v⟩
  have hline : Continuous line := by
    have heq : line = (fun v : ℝ => (z.re : ℂ) + Complex.I * (v : ℂ)) := by
      funext v
      apply Complex.ext <;> simp [line]
    rw [heq]
    fun_prop
  have hlinez : line z.im = z := by apply Complex.ext <;> rfl
  let V := line ⁻¹' U
  have hV : IsOpen V := hU.preimage hline
  have hzV : z.im ∈ V := by change line z.im ∈ U; rwa [hlinez]
  have hdense : Dense ((univ : Set ℝ) \ S) := dense_univ.sdiff_finite hS
  have hclosure : z.im ∈ closure (V \ S) := by
    apply mem_closure_iff.mpr
    intro O hO hzO
    obtain ⟨v, hv⟩ := hdense.inter_open_nonempty (O ∩ V) (hO.inter hV) ⟨z.im, hzO, hzV⟩
    exact ⟨v, hv.1.1, hv.1.2, hv.2.2⟩
  have : NeBot (𝓝[V \ S] z.im) := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hcont : ContinuousAt (fun v => f (line v)) z.im := by
    have hlocal : ContinuousAt f (line z.im) := by
      rw [hlinez]
      exact hf.continuousAt (hU.mem_nhds hz)
    exact hlocal.comp hline.continuousAt
  have hlim : Tendsto (fun v => f (line v)) (𝓝[V \ S] z.im) (𝓝 (f (line z.im))) :=
    hcont.mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ v in 𝓝[V \ S] z.im, c ≤ f (line v) := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact hbound (line v) hv.1 rfl hv.2
  simpa only [hlinez] using ge_of_tendsto hlim hevent

/-- The same open collar lies in the next original band, including
both lateral determinations. -/
theorem next_band_of_collar {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) {sign : Bool} {j : Fin m} (hj : j.val + 1 < m)
    {z : ℂ} (hz : z ∈ (geometry.room sign j).collar) :
    z ∈ (geometry.room sign ⟨j.val + 1, hj⟩).domain := by
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hnext : 0 < next.val := by dsimp [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  apply geometry.entering_overlap sign next hnext
  simpa only [hprev] using hz

/-- The physical imaginary heights of the two edges of every collar at
one fixed real coordinate, on both lateral determinations. -/
def collarEndpointHeights {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (u : ℝ) : Set ℝ :=
  Set.range (fun t : Bool × Fin m × Bool => lateralSign t.1 *
    ((geometry.room t.1 t.2.1).good u +
      if t.2.2 then (geometry.room t.1 t.2.1).collarWidth u
      else -(geometry.room t.1 t.2.1).collarWidth u))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Continuous inequalities on all named pieces extend across collar endpoints. -/
theorem le_of_named_proxy_pieces (B : CoupledProxyFamily G)
    {i : ι} {f : ℂ → ℝ} {z : ℂ} {c : ℝ}
    (hf : ContinuousOn f (B.domain i)) (hz : z ∈ B.domain i)
    (hbound : ∀ (w : ℂ) (sign : Bool),
      w ∈ coupledDomain (B.narrowing i).geometry sign p → w.re = z.re →
      ((∃ j : Fin m, j ≤ p ∧ w ∈ coupledInterior (A.test i).geometry sign j p) ∨
        ∃ j : Fin m, j < p ∧ w ∈ ((A.test i).geometry.room sign j).collar) → c ≤ f w) :
    c ≤ f z := by
  apply le_of_vertical_compl_finite (B.domain_open i) hf hz
    (collarEndpointHeights (A.test i).geometry z.re) (Set.finite_range _)
  intro w hw hreal hnot
  obtain ⟨sign, hsign⟩ := hw
  have hne (j : Fin m) (_hjp : j < p) :
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re -
          ((A.test i).geometry.room sign j).collarWidth w.re ∧
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re +
          ((A.test i).geometry.room sign j).collarWidth w.re := by
    constructor
    · intro heq
      apply hnot
      refine ⟨(sign, j, false), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
    · intro heq
      apply hnot
      refine ⟨(sign, j, true), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
  exact hbound w sign hsign hreal (coupledDomain_cover_away_endpoints (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hsign) hne)

end Hilbert16.PackageProofs.WeightedMaximum
