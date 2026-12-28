import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
/-!
# Vertical slices of the terminal coupled domain

Past the common start, the terminal coupled domain of one side is the full vertical
interval from the root room's lower edge to the last collar's top, and its inner side
ends at the last good contour. The good contours increase with the band.
Source: 03-separation.tex:114–147,1118–1147; 02-flags.tex:581–634.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalCauchyWindows

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}



/-- Consecutive good contours increase: the good-plus-collar top of one band lies below
the lowered good contour of the next band. -/
private theorem good_lt_succ {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {j : Fin m}
    (h : j.val + 1 < m) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign j).good u < (G.room sign ⟨j.val + 1, h⟩).good u := by
  have hj : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hk : (G.room sign ⟨j.val + 1, h⟩).start < u := by
    rw [G.common_start sign ⟨j.val + 1, h⟩]; exact hu
  have ho := (G.room sign j).ordered u hj
  have hn := G.contours_nested sign j h u hu
  have hc : 0 < (G.room sign j).collarWidth u := (G.room sign j).collar_positive u hj
  have hw : 0 < (G.room sign j).sideWidth u := (G.room sign j).side_positive u hj
  have hc' : 0 < (G.room sign ⟨j.val + 1, h⟩).collarWidth u :=
    (G.room sign ⟨j.val + 1, h⟩).collar_positive u hk
  linarith [ho.2.1, ho.2.2, hn]

/-- Consecutive good-plus-collar tops increase as well. -/
private theorem good_add_collar_lt_succ {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    {j : Fin m} (h : j.val + 1 < m) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign j).good u + (G.room sign j).collarWidth u <
      (G.room sign ⟨j.val + 1, h⟩).good u +
        (G.room sign ⟨j.val + 1, h⟩).collarWidth u := by
  have hj : (G.room sign j).start < u := by rw [G.common_start sign j]; exact hu
  have hk : (G.room sign ⟨j.val + 1, h⟩).start < u := by
    rw [G.common_start sign ⟨j.val + 1, h⟩]; exact hu
  have ho := (G.room sign j).ordered u hj
  have hn := G.contours_nested sign j h u hu
  have hw : 0 < (G.room sign j).sideWidth u := (G.room sign j).side_positive u hj
  have hc' : 0 < (G.room sign ⟨j.val + 1, h⟩).collarWidth u :=
    (G.room sign ⟨j.val + 1, h⟩).collar_positive u hk
  linarith [ho.2.1, ho.2.2, hn]

/-- The good contours are nondecreasing in the band index. -/
private theorem good_le_of_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    {j q : Fin m} (hjq : j.val ≤ q.val) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign j).good u ≤ (G.room sign q).good u := by
  suffices ∀ (q' : Fin m) (n : ℕ), q'.val = j.val + n →
      (G.room sign j).good u ≤ (G.room sign q').good u by
    exact this q (q.val - j.val) (by omega)
  intro q' n hn
  induction n generalizing q' with
  | zero =>
      have hq : q' = j := Fin.ext (by omega)
      subst hq
      exact le_rfl
  | succ n ih =>
      let prev : Fin m := ⟨q'.val - 1, by omega⟩
      have hprev : prev.val = j.val + n := by
        have hval : prev.val = q'.val - 1 := rfl
        omega
      have hlt : prev.val + 1 < m := by
        have hval : prev.val = q'.val - 1 := rfl
        omega
      have hqeq : (⟨prev.val + 1, hlt⟩ : Fin m) = q' := by
        apply Fin.ext
        show prev.val + 1 = q'.val
        omega
      have hstep : (G.room sign j).good u ≤ (G.room sign prev).good u := ih prev hprev
      have hgood := good_lt_succ G sign hlt hu
      rw [hqeq] at hgood
      exact hstep.trans hgood.le

/-- The good-plus-collar tops are nondecreasing in the band index. -/
private theorem good_add_collar_le_of_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    {j q : Fin m} (hjq : j.val ≤ q.val) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign j).good u + (G.room sign j).collarWidth u ≤
      (G.room sign q).good u + (G.room sign q).collarWidth u := by
  suffices ∀ (q' : Fin m) (n : ℕ), q'.val = j.val + n →
      (G.room sign j).good u + (G.room sign j).collarWidth u ≤
        (G.room sign q').good u + (G.room sign q').collarWidth u by
    exact this q (q.val - j.val) (by omega)
  intro q' n hn
  induction n generalizing q' with
  | zero =>
      have hq : q' = j := Fin.ext (by omega)
      subst hq
      exact le_rfl
  | succ n ih =>
      let prev : Fin m := ⟨q'.val - 1, by omega⟩
      have hprev : prev.val = j.val + n := by
        have hval : prev.val = q'.val - 1 := rfl
        omega
      have hlt : prev.val + 1 < m := by
        have hval : prev.val = q'.val - 1 := rfl
        omega
      have hqeq : (⟨prev.val + 1, hlt⟩ : Fin m) = q' := by
        apply Fin.ext
        show prev.val + 1 = q'.val
        omega
      have hstep := ih prev hprev
      have hgood := good_add_collar_lt_succ G sign hlt hu
      rw [hqeq] at hgood
      exact hstep.trans hgood.le

/-- The root room's lower edge is the lowest one. -/
private theorem lower_root_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    (h0 : 0 < m) (j : Fin m) {u : ℝ} (hu : G.commonStart < u) :
    (G.room sign (⟨0, h0⟩ : Fin m)).lower u ≤ (G.room sign j).lower u := by
  have key : ∀ n : ℕ, ∀ j' : Fin m, j'.val = n →
      (G.room sign (⟨0, h0⟩ : Fin m)).lower u ≤ (G.room sign j').lower u := by
    intro n
    induction n with
    | zero =>
        intro j' hj'
        have hje : j' = (⟨0, h0⟩ : Fin m) := Fin.ext (by simpa using hj')
        rw [hje]
    | succ n ih =>
        intro j' hj'
        have hjpos : 0 < j'.val := by omega
        let prev : Fin m := ⟨j'.val - 1, by omega⟩
        have hprevval : prev.val = n := by
          have hval : prev.val = j'.val - 1 := rfl
          omega
        have hstep : (G.room sign (⟨0, h0⟩ : Fin m)).lower u ≤
            (G.room sign prev).lower u := ih prev hprevval
        have hstart : G.commonStart < u := hu
        have hstartPrev : (G.room sign prev).start < u := by
          rw [G.common_start sign prev]; exact hu
        have hent := G.entering_boundary sign j' hjpos u hstart
        have hprevEq : (⟨j'.val - 1, by omega⟩ : Fin m) = prev := Fin.ext rfl
        rw [hprevEq] at hent
        have hord := (G.room sign prev).ordered u hstartPrev
        have hlt : (G.room sign prev).lower u < (G.room sign j').lower u := by
          rw [hent]
          exact hord.1
        exact hstep.trans hlt.le
  exact key j.val j rfl

/-- The vertical slices of the terminal coupled domain and of its inner side, and the
monotone good contours. Source: 03-separation.tex:114–147,1118–1147; 02-flags.tex:581–634. -/
theorem terminal_inner_slice (G : AngularGeometry P) (sign : Bool) (p : Fin m) :
    (∀ j : Fin m, j ≤ p → ∀ u, G.commonStart < u →
      (G.room sign j).good u ≤ (G.room sign p).good u) ∧
    (∀ z : ℂ, z ∈ terminalCoupledDomain G sign p ↔
      G.commonStart < z.re ∧ (G.room sign ⟨0, p.pos⟩).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (G.room sign p).good z.re + (G.room sign p).collarWidth z.re) ∧
    (∀ z : ℂ, (z ∈ terminalCoupledDomain G sign p ∧
        signedHeight sign z < (G.room sign p).good z.re) ↔
      G.commonStart < z.re ∧ (G.room sign ⟨0, p.pos⟩).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (G.room sign p).good z.re) := by
  have hslice : ∀ z : ℂ, z ∈ terminalCoupledDomain G sign p ↔
      G.commonStart < z.re ∧ (G.room sign ⟨0, p.pos⟩).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (G.room sign p).good z.re + (G.room sign p).collarWidth z.re := by
    intro z
    constructor
    · rintro ⟨hcd, htop⟩
      obtain ⟨j, hjq, hroom, _⟩ := hcd
      have hstart : G.commonStart < z.re := by
        rw [← G.common_start sign j]
        exact hroom.1
      exact ⟨hstart, lt_of_le_of_lt (lower_root_le G sign p.pos j hstart) hroom.2.1, htop⟩
    · rintro ⟨hstart, hlow, htop⟩
      have hrootS : (⟨0, p.pos⟩ : Fin m) ∈
          (Finset.Iic p).filter (fun j => (G.room sign j).lower z.re < signedHeight sign z) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, hlow⟩
        show (0 : ℕ) ≤ p.val
        omega
      have hSne : ((Finset.Iic p).filter
          (fun j => (G.room sign j).lower z.re < signedHeight sign z)).Nonempty :=
        ⟨_, hrootS⟩
      let S : Finset (Fin m) :=
        (Finset.Iic p).filter (fun j => (G.room sign j).lower z.re < signedHeight sign z)
      let jm : Fin m := S.max' hSne
      have hjmS : jm ∈
          (Finset.Iic p).filter (fun j => (G.room sign j).lower z.re < signedHeight sign z) :=
        Finset.max'_mem S hSne
      have hjmle : jm ≤ p := Finset.mem_Iic.mp (Finset.mem_filter.mp hjmS).1
      have hjmlow : (G.room sign jm).lower z.re < signedHeight sign z :=
        (Finset.mem_filter.mp hjmS).2
      have hmax : ∀ b, b ∈ (Finset.Iic p).filter
          (fun j => (G.room sign j).lower z.re < signedHeight sign z) → b ≤ jm := by
        intro b hb
        exact Finset.le_max' S b hb
      by_cases hjp : jm.val = p.val
      · have hjm_p : jm = p := Fin.ext hjp
        have hstartp : (G.room sign p).start < z.re := by
          rw [G.common_start sign p]; exact hstart
        have hordp := (G.room sign p).ordered z.re hstartp
        have hcwp : 0 < (G.room sign p).collarWidth z.re :=
          (G.room sign p).collar_positive z.re hstartp
        have hswp : 0 < (G.room sign p).sideWidth z.re :=
          (G.room sign p).side_positive z.re hstartp
        have hlowp : (G.room sign p).lower z.re < signedHeight sign z := by
          rw [← hjm_p]
          exact hjmlow
        have hupper : signedHeight sign z < (G.room sign p).upper z.re := by
          linarith [hordp.2.1, hordp.2.2, hcwp, hswp, htop]
        have hcd : z ∈ coupledDomain G sign p := by
          refine ⟨p, le_rfl, ⟨hstartp, hlowp, hupper⟩, ?_⟩
          rw [if_neg (lt_irrefl p)]
          linarith [hordp.2.1, hswp, htop]
        exact ⟨hcd, htop⟩
      · have hjne : jm ≠ p := fun h => hjp (by rw [h])
        have hjlt : jm < p := lt_of_le_of_ne hjmle hjne
        have hltval : jm.val < p.val := hjlt
        have hnext : jm.val + 1 < m := by
          have := jm.isLt
          omega
        let jn : Fin m := ⟨jm.val + 1, hnext⟩
        have hjnval : jn.val = jm.val + 1 := rfl
        have hjnle : jn ≤ p := by
          show jm.val + 1 ≤ p.val
          omega
        have hjn_not : ¬ ((G.room sign jn).lower z.re < signedHeight sign z) := by
          intro hlt
          have hmem : jn ∈ (Finset.Iic p).filter
              (fun j => (G.room sign j).lower z.re < signedHeight sign z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hjnle, hlt⟩
          have hle : jn ≤ jm := hmax jn hmem
          have hleval : jm.val + 1 ≤ jm.val := hle
          omega
        have hy_le : signedHeight sign z ≤ (G.room sign jn).lower z.re := not_lt.mp hjn_not
        have hjpos : 0 < jn.val := by
          show 0 < jm.val + 1
          omega
        have hent := G.entering_boundary sign jn hjpos z.re hstart
        have hprevEq : (⟨jn.val - 1, by omega⟩ : Fin m) = jm := Fin.ext (by
          show jm.val + 1 - 1 = jm.val
          omega)
        rw [hprevEq] at hent
        have hy_le' : signedHeight sign z ≤
            (G.room sign jm).good z.re - (G.room sign jm).collarWidth z.re := by
          rw [← hent]
          exact hy_le
        have hstartj : (G.room sign jm).start < z.re := by
          rw [G.common_start sign jm]; exact hstart
        have hordj := (G.room sign jm).ordered z.re hstartj
        have hcwj := (G.room sign jm).collar_positive z.re hstartj
        have hswj := (G.room sign jm).side_positive z.re hstartj
        have htopj : signedHeight sign z <
            (G.room sign jm).good z.re + (G.room sign jm).collarWidth z.re := by
          linarith
        have hupperj : signedHeight sign z < (G.room sign jm).upper z.re := by
          linarith [hordj.2.1, hordj.2.2, hcwj, hswj]
        have hcd : z ∈ coupledDomain G sign p := by
          refine ⟨jm, hjmle, ⟨hstartj, hjmlow, hupperj⟩, ?_⟩
          rw [if_pos hjlt]
          exact htopj
        refine ⟨hcd, ?_⟩
        exact lt_of_lt_of_le htopj
          (good_add_collar_le_of_le G sign (le_of_lt hjlt) hstart)
  refine ⟨?_, hslice, ?_⟩
  · intro j hj u hu
    exact good_le_of_le G sign hj hu
  · intro z
    constructor
    · rintro ⟨hz, hgood⟩
      obtain ⟨hstart, hlow, _⟩ := hslice z |>.mp hz
      exact ⟨hstart, hlow, hgood⟩
    · rintro ⟨hstart, hlow, hgood⟩
      have hcwp : 0 < (G.room sign p).collarWidth z.re :=
        (G.room sign p).collar_positive z.re (by rw [G.common_start sign p]; exact hstart)
      exact ⟨hslice z |>.mpr ⟨hstart, hlow, by linarith⟩, hgood⟩

end Hilbert16.PackageProofs.TerminalCauchyWindows
