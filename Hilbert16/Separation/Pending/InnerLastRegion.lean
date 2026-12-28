import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-!
On the nonnegative side of one lateral sign, a point of the coupled domain at a
nonroot index lies below the good contour of the preceding band, in the upper
half of its collar inside the outer room, or in the closed outer piece.
Source: 02-flags.tex:581–634; 03-separation.tex:270–294.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k}

private theorem innerLast_side_height_strictMono {P : FreePath F}
    (geom : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geom.commonStart < u) :
    StrictMono (fun j : Fin m => (geom.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (geom.room sign j.castSucc).start < u := by
      rw [geom.common_start]
      exact hu
    have hn : (geom.room sign j.succ).start < u := by
      rw [geom.common_start]
      exact hu
    have hnest := geom.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hsideWidth := (geom.room sign j.castSucc).side_positive u hj
    have hnextWidth := (geom.room sign j.succ).side_positive u hn
    have hnextCollar := (geom.room sign j.succ).collar_positive u hn
    have hnext := ((geom.room sign j.succ).ordered u hn).2.1
    change (geom.room sign j.castSucc).side u + (geom.room sign j.castSucc).sideWidth u <
      (geom.room sign j.succ).good u - (geom.room sign j.succ).collarWidth u at hnest
    linarith

private theorem innerLast_collar_below_later_good {P : FreePath F}
    (geom : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geom.commonStart < u) {j q : Fin m} (hjq : j < q) :
    (geom.room sign j).good u + (geom.room sign j).collarWidth u <
      (geom.room sign q).good u := by
  let prev : Fin m := ⟨q.val - 1, by have := q.isLt; omega⟩
  have hprev : prev.val + 1 < m := by
    have := q.isLt
    change j.val < q.val at hjq
    dsimp only [prev]
    omega
  have hnext : (⟨prev.val + 1, hprev⟩ : Fin m) = q := by
    apply Fin.ext
    change j.val < q.val at hjq
    dsimp only [prev]
    omega
  have hnest := geom.contours_nested sign prev hprev u hu
  rw [hnext] at hnest
  have hs : (geom.room sign j).start < u := by
    rw [geom.common_start]
    exact hu
  have hp : (geom.room sign prev).start < u := by
    rw [geom.common_start]
    exact hu
  have hqstart : (geom.room sign q).start < u := by
    rw [geom.common_start]
    exact hu
  have horder := ((geom.room sign j).ordered u hs).2.1
  have hwidth := (geom.room sign j).side_positive u hs
  have hprevWidth := (geom.room sign prev).side_positive u hp
  have hqCollar := (geom.room sign q).collar_positive u hqstart
  have hle : j ≤ prev := by
    change j.val ≤ q.val - 1
    change j.val < q.val at hjq
    omega
  have hmono := (innerLast_side_height_strictMono geom sign hu).monotone hle
  linarith

/- Proof sketch. Let `z ∈ coupledDomain geom sign p` through the band `j ≤ p`.
First, for `j < q` (all at `u = z.re > commonStart`):
`good_j + collar_j < good_q` by induction on `q.val - j.val`, using
`ordered` (`good + collar < side - sideWidth`) and `contours_nested`
(`side_j + sideWidth_j < good_{j+1} - collar_{j+1}`) and `collar_positive`.
Case `j = p`: `z ∈ room p`; if `good_q + collar_q ≤ height` then `z` is in
`coupledClosedInterior geom sign p p` (its first clause at the index
`⟨p.val - 1, _⟩ = q`, the second vacuous); otherwise the first or second
alternative according to `height < good_q`. Case `j < p`, so `j ≤ q`: if
`j < q` the chain gives the first alternative; if `j = q`, `height < good_q + collar_q`,
and either `height < good_q`, or `z ∈ (room sign q).collar ⊆ room sign p`
(`entering_overlap` at `p`, index `⟨p.val - 1, _⟩ = q`). -/
/-- Regions of the coupled domain at the last inner level. -/
theorem inner_last_region {P : FreePath F} (geom : AngularGeometry P) {p q : Fin m}
    (hqp : q.val + 1 = p.val) {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain geom sign p) (hstart : geom.commonStart < z.re)
    (hnn : 0 ≤ signedHeight sign z) :
    signedHeight sign z < (geom.room sign q).good z.re ∨
      ((geom.room sign q).good z.re ≤ signedHeight sign z ∧
        signedHeight sign z < (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re ∧
        z ∈ (geom.room sign p).domain) ∨
      z ∈ coupledClosedInterior geom sign p p := by
  rcases hz with ⟨j, hjp, hzj, hstop⟩
  by_cases hinner : j < p
  · have hsmall : signedHeight sign z <
        (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
      simpa only [hinner, ↓reduceIte] using hstop
    by_cases hjlt : j < q
    · have hchain := innerLast_collar_below_later_good geom sign hstart hjlt
      exact Or.inl (hsmall.trans hchain)
    · have hjqeq : j = q := by
        apply Fin.ext
        change ¬ j.val < q.val at hjlt
        omega
      subst j
      by_cases hbelow : signedHeight sign z < (geom.room sign q).good z.re
      · exact Or.inl hbelow
      · have hge : (geom.room sign q).good z.re ≤ signedHeight sign z := le_of_not_gt hbelow
        have hcollar : z ∈ (geom.room sign q).collar := by
          change z ∈ (geom.room sign q).domain ∧
            |signedHeight sign z - (geom.room sign q).good z.re| <
              (geom.room sign q).collarWidth z.re
          refine ⟨hzj, ?_⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith
        have hp : 0 < p.val := by omega
        have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = q := by
          apply Fin.ext
          have hprevVal : p.val - 1 = q.val := by omega
          exact hprevVal
        have hcollarPrev : z ∈ (geom.room sign ⟨p.val - 1, by omega⟩).collar := by
          rw [hprev]
          exact hcollar
        have hzroomp : z ∈ (geom.room sign p).domain :=
          geom.entering_overlap sign p hp hcollarPrev
        exact Or.inr (Or.inl ⟨hge, hsmall, hzroomp⟩)
  · have hjpeq : j = p := le_antisymm hjp (le_of_not_gt hinner)
    subst j
    by_cases htop : (geom.room sign q).good z.re +
        (geom.room sign q).collarWidth z.re ≤ signedHeight sign z
    · have hclosed : z ∈ coupledClosedInterior geom sign p p := by
        change z ∈ (geom.room sign p).domain ∧
          (∀ h : 0 < p.val,
            (geom.room sign ⟨p.val - 1, by omega⟩).good z.re +
              (geom.room sign ⟨p.val - 1, by omega⟩).collarWidth z.re ≤
                signedHeight sign z) ∧
          (p < p → signedHeight sign z ≤
            (geom.room sign p).good z.re - (geom.room sign p).collarWidth z.re)
        refine ⟨hzj, ?_, ?_⟩
        · intro h
          have hprev : (⟨p.val - 1, by omega⟩ : Fin m) = q := by
            apply Fin.ext
            have hprevVal : p.val - 1 = q.val := by omega
            exact hprevVal
          rw [hprev]
          exact htop
        · intro h
          exact (lt_irrefl p h).elim
      exact Or.inr (Or.inr hclosed)
    · have hsmall : signedHeight sign z <
          (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re :=
        lt_of_not_ge htop
      by_cases hbelow : signedHeight sign z < (geom.room sign q).good z.re
      · exact Or.inl hbelow
      · exact Or.inr (Or.inl ⟨le_of_not_gt hbelow, hsmall, hzj⟩)

end Hilbert16.Separation
