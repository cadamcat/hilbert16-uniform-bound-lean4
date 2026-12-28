import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedRooms
/-! # Rejoin the predecessor of an entering band

Change the good contour of one band and the lower edge of the next band.
The earlier and later rooms keep their determinations. The new collar
fits between its old lower edge and its buffered side.
Source: `02-flags.tex:581–619`; `03-separation.tex:115–118`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Replace a single good collar and the entering lower edge that it sets.
All room parameters other than the joining angle and the good collar stay
fixed. The supplied sizes are read only after the common start. -/
theorem AngularGeometry.exists_rejoin_one_with_joins (G : AngularGeometry P) (p : Fin m) (ε : ℝ) (ε0 : 0 < ε)
    (good width : Bool → ℝ → ℝ) (continuousGood : ∀ sign, Continuous (good sign))
    (smoothGood : ∀ sign, ContDiffOn ℝ (⊤ : ℕ∞) (good sign) (Ioi G.commonStart))
    (continuousWidth : ∀ sign, Continuous (width sign))
    (order : ∀ sign u, G.commonStart < u →
      (G.room sign p).good u ≤ good sign u ∧
      (G.room sign p).good u - (G.room sign p).collarWidth u ≤ good sign u - width sign u ∧
      good sign u + width sign u < (G.room sign p).side u - (G.room sign p).sideWidth u)
    (small : ∀ sign u, G.commonStart < u → 0 < width sign u ∧ width sign u < good sign u / 4)
    (bounds : ∀ sign u, G.commonStart < u → ε / (G.constant * (P.rate p u) ^ 2) ≤ width sign u ∧
      width sign u ≤ G.constant * ε / (P.rate p u) ^ 2 ∧ width sign u ≤ ε / (4 * (P.rate p u) ^ 2))
    (angle : ∀ sign u, G.commonStart < u →
      Real.cos (((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im) = ε / P.rate p u)
    (phase : ∀ sign u, G.commonStart < u →
      0 < lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im ∧
      lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im < Real.pi / 2)
    (cost : ∀ sign z, z ∈ (G.room sign p).domain → |signedHeight sign z - good sign z.re| < width sign z.re →
      ((G.determination sign p).scale p z).re ≤ G.constant * ε * P.joinCost p z.re)
    (laterCost : ∀ sign i z, p < i → z ∈ (G.room sign p).domain → |signedHeight sign z - good sign z.re| < width sign z.re →
      |((G.determination sign p).scale i z).re| ≤ G.error.value z.re * P.joinCost p z.re) :
    ∃ H : AngularGeometry P,
      H.commonStart = G.commonStart ∧ H.determination = G.determination ∧ H.sideWeight = G.sideWeight ∧
      H.sidePower = G.sidePower ∧ H.epsilon = (fun j => if j = p then ε else G.epsilon j) ∧
      H.constant = G.constant ∧ H.error = G.error ∧ H.jetOrder = G.jetOrder ∧
      H.polylogPower = G.polylogPower ∧ H.bufferPower = G.bufferPower ∧
      (∀ sign j, (H.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j, (H.room sign j).side = (G.room sign j).side ∧ (H.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (H.room sign j).upper = (G.room sign j).upper) ∧
      (∀ sign j, j.val = 0 → (H.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j, j.val ≠ p.val + 1 → (H.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j, j ≠ p → (H.room sign j).good = (G.room sign j).good ∧
        (H.room sign j).collarWidth = (G.room sign j).collarWidth) ∧
      ∀ sign, (H.room sign p).good = good sign ∧ (H.room sign p).collarWidth = width sign := by
  let E (j : Fin m) := if j = p then ε else G.epsilon j
  let g (sign : Bool) (j : Fin m) := if j = p then good sign else (G.room sign j).good
  let w (sign : Bool) (j : Fin m) := if j = p then width sign else (G.room sign j).collarWidth
  let l (sign : Bool) (j : Fin m) := if j.val = p.val + 1 then good sign - width sign else (G.room sign j).lower
  have atStart (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) : (G.room sign j).start < u :=
    (G.common_start sign j).trans_lt hu
  have atCommon (sign : Bool) (j : Fin m) {u : ℝ} (hu : (G.room sign j).start < u) : G.commonStart < u :=
    (G.common_start sign j).symm.trans_lt hu
  have contG (sign : Bool) (j : Fin m) : Continuous (g sign j) := by
    by_cases h : j = p <;> simp [g, h, continuousGood, (G.room sign j).continuous_good]
  have oldOrdered (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :=
    (G.room sign j).ordered u (atStart sign j hu)
  have moves (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
      (G.room sign j).good u ≤ g sign j u ∧
      (G.room sign j).good u - (G.room sign j).collarWidth u ≤ g sign j u - w sign j u ∧
      g sign j u + w sign j u < (G.room sign j).side u - (G.room sign j).sideWidth u := by
    by_cases h : j = p
    · simpa [h, g, w] using order sign u hu
    · simpa only [g, w, if_neg h, le_refl, true_and] using (oldOrdered sign j hu).2.1
  have enter (sign : Bool) (j : Fin m) (hj : 0 < j.val) (u : ℝ) (hu : G.commonStart < u) :
      l sign j u = g sign ⟨j.val - 1, by omega⟩ u - w sign ⟨j.val - 1, by omega⟩ u := by
    by_cases h : j.val = p.val + 1
    · have eq : (⟨j.val - 1, by omega⟩ : Fin m) = p := Fin.ext (by change j.val - 1 = p.val; omega)
      simp [l, h, eq, g, w]
    · have ne : (⟨j.val - 1, by omega⟩ : Fin m) ≠ p := fun eq => h (by have := congrArg Fin.val eq; simp only at this; omega)
      simpa only [l, if_neg h, g, w, if_neg ne] using G.entering_boundary sign j hj u hu
  have raises (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) : (G.room sign j).lower u ≤ l sign j u := by
    by_cases h : 0 < j.val
    · rw [G.entering_boundary sign j h u hu, enter sign j h u hu]
      exact (moves sign ⟨j.val - 1, by omega⟩ hu).2.1
    · have root : j.val = 0 := by omega
      simp [l, root]
  have lowerGood (sign : Bool) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) : l sign j u < g sign j u - w sign j u := by
    by_cases h : 0 < j.val
    · let i : Fin m := ⟨j.val - 1, by omega⟩
      have next : i.val + 1 < m := by have := j.isLt; dsimp [i]; omega
      have eq : (⟨i.val + 1, next⟩ : Fin m) = j := Fin.ext (by dsimp [i]; omega)
      have nest := G.contours_nested sign i next u hu
      rw [eq] at nest
      have s0 := (G.room sign i).side_positive u (atStart sign i hu)
      have w0 : 0 < w sign i u := by
        by_cases hi : i = p
        · simpa [w, hi] using (small sign u hu).1
        · simpa [w, hi] using (G.room sign i).collar_positive u (atStart sign i hu)
      have advance := (moves sign i hu).2.2
      have inner := (moves sign j hu).2.1
      rw [enter sign j h u hu]
      change g sign i u - w sign i u < _
      linarith
    · have root : j.val = 0 := by omega
      simpa [l, root] using (oldOrdered sign j hu).1.trans_le (moves sign j hu).2.1
  let B (sign : Bool) (j : Fin m) : BandRoom sign :=
    { G.room sign j with
      lower := l sign j
      good := g sign j
      collarWidth := w sign j
      continuous_lower := by
        by_cases h : j.val = p.val + 1
        · simpa only [l, if_pos h] using (continuousGood sign).sub (continuousWidth sign)
        · simpa [l, h] using (G.room sign j).continuous_lower
      continuous_good := contG sign j
      smooth_good := by
        by_cases h : j = p
        · simpa only [g, if_pos h, G.common_start] using smoothGood sign
        · simpa [g, h] using (G.room sign j).smooth_good
      collar_positive := fun u hu => by
        by_cases h : j = p
        · simpa [w, h] using (small sign u (atCommon sign j hu)).1
        · simpa [w, h] using (G.room sign j).collar_positive u hu
      collar_small := fun u hu => by
        by_cases h : j = p
        · have hs := small sign u (atCommon sign j hu)
          simpa [g, w, h] using And.intro (by linarith [hs.1, hs.2] : 0 < good sign u) hs.2
        · simpa [g, w, h] using (G.room sign j).collar_small u hu
      ordered := fun u hu =>
        ⟨lowerGood sign j (atCommon sign j hu), (moves sign j (atCommon sign j hu)).2.2, (G.room sign j).ordered u hu |>.2.2⟩ }
  have within (sign : Bool) (j : Fin m) : (B sign j).domain ⊆ (G.room sign j).domain := by
    intro z hz
    exact ⟨hz.1, (raises sign j (atCommon sign j hz.1)).trans_lt hz.2.1, hz.2.2⟩
  have fringe (sign : Bool) (j : Fin m) : (B sign j).fringe ⊆ (G.room sign j).fringe := by
    intro z hz
    exact ⟨within sign j hz.1, (moves sign j (atCommon sign j hz.1.1)).2.1.trans_lt hz.2.1, hz.2.2⟩
  have first (sign : Bool) (j : Fin m) (hj : j.val = 0) : (B sign j).lower = (G.room sign j).lower := by
    change l sign j = _
    simp [l, hj]
  refine ⟨rejoinedRooms G B E ?_ G.common_start within fringe (fun _ _ => rfl) (fun _ _ => rfl) first
    (fun sign j u hu => (moves sign j hu).1) (fun sign j u hu => (moves sign j hu).2.1) ?_ ?_ ?_ ?_ ?_ ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, within, (fun _ _ => ⟨rfl, rfl, rfl⟩), first, ?_, ?_, ?_⟩
  · intro j
    by_cases h : j = p <;> simp [E, h, ε0, G.epsilon_positive j]
  · intro sign j hj u hu
    exact enter sign j hj u hu
  · intro sign j u hu
    by_cases h : j = p
    · subst j
      simpa [B, w, E] using bounds sign u hu
    · simpa [B, w, E, h] using And.intro (G.collar_width_lower sign j u (atStart sign j hu))
        ⟨G.collar_width_upper sign j u (atStart sign j hu), G.collar_width_quarter sign j u (atStart sign j hu)⟩
  · intro sign j u hu
    by_cases h : j = p
    · subst j
      simpa [B, g, E] using angle sign u hu
    · simpa [B, g, E, h] using G.good_equation sign j u (atStart sign j hu)
  · intro sign j u hu
    by_cases h : j = p
    · subst j
      simpa [B, g] using phase sign u hu
    · simpa [B, g, h] using G.good_phase sign j u (atStart sign j hu)
  · intro sign j z hz
    by_cases h : j = p
    · subst j
      exact (by simpa [E] using cost sign z (within sign p hz.1) (by simpa [B, g, w] using hz.2))
    · exact (by simpa [E, h] using G.good_cost sign j z ⟨within sign j hz.1, by simpa [B, g, w, h] using hz.2⟩)
  · intro sign j i z hj hz
    by_cases h : j = p
    · subst j
      exact laterCost sign i z hj (within sign p hz.1) (by simpa [B, g, w] using hz.2)
    · exact G.later_join_cost sign j i z hj ⟨within sign j hz.1, by simpa [B, g, w, h] using hz.2⟩
  · intro sign j notNext
    change l sign j = _
    simp [l, notNext]
  · intro sign j other
    change g sign j = _ ∧ w sign j = _
    simp [g, w, other]
  · intro sign
    change g sign p = good sign ∧ w sign p = width sign
    simp [g, w]

/-- The good collar and the side receipts after rejoining one band. -/
theorem AngularGeometry.exists_rejoin_one (G : AngularGeometry P) (p : Fin m) (ε : ℝ) (ε0 : 0 < ε)
    (good width : Bool → ℝ → ℝ) (continuousGood : ∀ sign, Continuous (good sign))
    (smoothGood : ∀ sign, ContDiffOn ℝ (⊤ : ℕ∞) (good sign) (Ioi G.commonStart))
    (continuousWidth : ∀ sign, Continuous (width sign))
    (order : ∀ sign u, G.commonStart < u →
      (G.room sign p).good u ≤ good sign u ∧
      (G.room sign p).good u - (G.room sign p).collarWidth u ≤ good sign u - width sign u ∧
      good sign u + width sign u < (G.room sign p).side u - (G.room sign p).sideWidth u)
    (small : ∀ sign u, G.commonStart < u → 0 < width sign u ∧ width sign u < good sign u / 4)
    (bounds : ∀ sign u, G.commonStart < u → ε / (G.constant * (P.rate p u) ^ 2) ≤ width sign u ∧
      width sign u ≤ G.constant * ε / (P.rate p u) ^ 2 ∧ width sign u ≤ ε / (4 * (P.rate p u) ^ 2))
    (angle : ∀ sign u, G.commonStart < u →
      Real.cos (((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im) = ε / P.rate p u)
    (phase : ∀ sign u, G.commonStart < u →
      0 < lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im ∧
      lateralSign sign * ((G.determination sign p).logarithm p (atHeight sign u (good sign u))).im < Real.pi / 2)
    (cost : ∀ sign z, z ∈ (G.room sign p).domain → |signedHeight sign z - good sign z.re| < width sign z.re →
      ((G.determination sign p).scale p z).re ≤ G.constant * ε * P.joinCost p z.re)
    (laterCost : ∀ sign i z, p < i → z ∈ (G.room sign p).domain → |signedHeight sign z - good sign z.re| < width sign z.re →
      |((G.determination sign p).scale i z).re| ≤ G.error.value z.re * P.joinCost p z.re) :
    ∃ H : AngularGeometry P,
      H.commonStart = G.commonStart ∧ H.determination = G.determination ∧ H.sideWeight = G.sideWeight ∧
      H.sidePower = G.sidePower ∧ H.epsilon = (fun j => if j = p then ε else G.epsilon j) ∧
      H.constant = G.constant ∧ H.error = G.error ∧ H.jetOrder = G.jetOrder ∧
      H.polylogPower = G.polylogPower ∧ H.bufferPower = G.bufferPower ∧
      (∀ sign j, (H.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j, (H.room sign j).side = (G.room sign j).side ∧ (H.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (H.room sign j).upper = (G.room sign j).upper) ∧
      (∀ sign j, j.val = 0 → (H.room sign j).lower = (G.room sign j).lower) ∧
      ∀ sign, (H.room sign p).good = good sign ∧ (H.room sign p).collarWidth = width sign := by
  obtain ⟨H, a, b, c, d, e, f, g, h, i, j, k, l, o, _, _, q⟩ :=
    AngularGeometry.exists_rejoin_one_with_joins G p ε ε0 good width continuousGood smoothGood
      continuousWidth order small bounds angle phase cost laterCost
  exact ⟨H, a, b, c, d, e, f, g, h, i, j, k, l, o, q⟩

#print axioms AngularGeometry.exists_rejoin_one_with_joins
#print axioms AngularGeometry.exists_rejoin_one

end Hilbert16.CleanRoom
