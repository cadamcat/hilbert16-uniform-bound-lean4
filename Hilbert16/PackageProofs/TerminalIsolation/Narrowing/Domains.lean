import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
/-!
# Open terminal domains and their central and boundary points

The last good contour and the real ray belong to the narrowed inner
domain. Openness uses the continuous quadratic last collar width.
Source: 03-separation.tex:1065–1147,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem isOpen_terminalCoupledDomain_narrowing {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (last : p.val + 1 = m) (sign : Bool)
    (hc : IsOpen (coupledDomain geometry sign p)) :
    IsOpen (coupledDomain (terminalNarrowing geometry p last).geometry sign p ∩
      {z | signedHeight sign z <
        ((terminalNarrowing geometry p last).geometry.room sign p).good z.re +
          ((terminalNarrowing geometry p last).geometry.room sign p).collarWidth z.re}) := by
  change IsOpen (coupledDomain (terminalNarrowGeometry geometry p last) sign p ∩
    {z | signedHeight sign z <
      ((terminalNarrowGeometry geometry p last).room sign p).good z.re +
        ((terminalNarrowGeometry geometry p last).room sign p).collarWidth z.re})
  rw [terminalNarrow_coupledDomain_eq geometry p last sign]
  have hheight : Continuous (signedHeight sign) :=
    continuous_const.mul Complex.continuous_im
  have hterm : IsOpen {z : ℂ | signedHeight sign z <
      ((terminalNarrowGeometry geometry p last).room sign p).good z.re +
        ((terminalNarrowGeometry geometry p last).room sign p).collarWidth z.re} := by
    have hgood : ((terminalNarrowGeometry geometry p last).room sign p).good =
        (geometry.room sign p).good := by
      simpa only [terminalNarrowGeometry] using terminalNarrowRoom_good geometry p sign p
    have hwidth : ((terminalNarrowGeometry geometry p last).room sign p).collarWidth =
        terminalCollarLowerBound geometry p := by
      funext u
      simp [terminalNarrowGeometry, terminalNarrowRoom]
    rw [hgood, hwidth]
    exact isOpen_lt hheight
      (((geometry.room sign p).continuous_good.add
        (continuous_terminalCollarLowerBound geometry p)).comp Complex.continuous_re)
  exact hc.inter hterm

theorem goodContour_mem_room {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈ (geometry.room sign p).domain ∧
      signedHeight sign (atHeight sign u ((geometry.room sign p).good u)) =
        (geometry.room sign p).good u ∧
      (geometry.room sign p).good u < (geometry.room sign p).side u := by
  let B := geometry.room sign p
  obtain ⟨hlo, hside, hupper⟩ := B.ordered u hu
  have hcw : 0 < B.collarWidth u := B.collar_positive u hu
  have hsw : 0 < B.sideWidth u := B.side_positive u hu
  have hgoodSide : B.good u < B.side u := by linarith
  have hsideUpper : B.side u < B.upper u := by linarith
  have hgoodLower : B.lower u < B.good u := by linarith
  have hre : (atHeight sign u (B.good u)).re = u := by simp [atHeight]
  have him : signedHeight sign (atHeight sign u (B.good u)) = B.good u := by
    cases sign <;> simp [signedHeight, atHeight, lateralSign]
  refine ⟨?_, him, hgoodSide⟩
  unfold BandRoom.domain
  simp only [Set.mem_setOf_eq]
  rw [hre, him]
  exact ⟨hu, hgoodLower, lt_trans hgoodSide hsideUpper⟩

theorem goodContour_mem_terminalInterior {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈ coupledInterior geometry sign p p := by
  obtain ⟨hroom, hheight, _⟩ := goodContour_mem_room geometry sign p hu
  refine ⟨hroom, ?_, ?_⟩
  · intro hp
    let prev : Fin m := ⟨p.val - 1, by omega⟩
    have hprevval : prev.val = p.val - 1 := rfl
    have hnextval : prev.val + 1 = p.val := by omega
    have hnext : prev.val + 1 < m := by rw [hnextval]; exact p.isLt
    have hsucc : (⟨prev.val + 1, hnext⟩ : Fin m) = p := by
      apply Fin.ext
      exact hnextval
    have huCommon : geometry.commonStart < u := by
      rw [← geometry.common_start sign p]
      exact hu
    have hstartPrev : (geometry.room sign prev).start < u := by
      rw [geometry.common_start]
      exact huCommon
    have hstartP : (geometry.room sign p).start < u := by
      rw [geometry.common_start]
      exact huCommon
    have hprevOrdered := (geometry.room sign prev).ordered u hstartPrev
    have hprevSideWidth := (geometry.room sign prev).side_positive u hstartPrev
    have hprevGoodSide : (geometry.room sign prev).good u +
        (geometry.room sign prev).collarWidth u < (geometry.room sign prev).side u := by
      linarith [hprevOrdered.2.1, hprevSideWidth]
    have hcont := geometry.contours_nested sign prev hnext u huCommon
    rw [hsucc] at hcont
    have hcwP := (geometry.room sign p).collar_positive u hstartP
    have hprevTop : (geometry.room sign prev).good u +
        (geometry.room sign prev).collarWidth u < (geometry.room sign p).good u := by
      linarith
    rw [hheight]
    simpa [atHeight, prev] using hprevTop
  · intro hp
    exact (lt_irrefl p hp).elim


/-- The real ray belongs to every coupled prefix past its common start. -/
theorem terminal_ray_mem_coupled {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (u : ℂ) ∈ coupledDomain geometry sign p := by
  let root : Fin m := ⟨0, p.pos⟩
  have hrootStart : (geometry.room sign root).start < u := by
    rw [geometry.common_start]
    exact hu
  have hroot := geometry.root_ray root rfl sign u hrootStart
  have hrootLe : root ≤ p := Nat.zero_le _
  have hheight : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
  refine ⟨root, hrootLe, hroot, ?_⟩
  by_cases hj : root < p
  · have hgood := (geometry.room sign root).collar_small u hrootStart
    have hwidth := (geometry.room sign root).collar_positive u hrootStart
    simpa [hj, hheight] using add_pos hgood.1 hwidth
  · have hpStart : (geometry.room sign p).start < u := by
      rw [geometry.common_start]
      exact hu
    have hordered := (geometry.room sign p).ordered u hpStart
    have hgood := (geometry.room sign p).collar_small u hpStart
    have hwidth := (geometry.room sign p).collar_positive u hpStart
    have hsideWidth := (geometry.room sign p).side_positive u hpStart
    have hside : 0 < (geometry.room sign p).side u := by linarith [hordered.2.1]
    simpa [hj, hheight] using hside

/-- The real ray also lies below the top of the last collar. -/
theorem terminal_ray_mem_inner {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (u : ℂ) ∈ coupledDomain geometry sign p ∩
      {z | signedHeight sign z <
        (geometry.room sign p).good z.re + (geometry.room sign p).collarWidth z.re} := by
  have hpStart : (geometry.room sign p).start < u := by
    rw [geometry.common_start]
    exact hu
  refine ⟨terminal_ray_mem_coupled geometry sign p hu, ?_⟩
  have hgood := (geometry.room sign p).collar_small u hpStart
  have hwidth := (geometry.room sign p).collar_positive u hpStart
  simpa [signedHeight] using add_pos hgood.1 hwidth

/-- The last good contour is inside the open terminal domain. -/
theorem goodContour_mem_terminalDomain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : geometry.commonStart < u) :
    atHeight sign u ((geometry.room sign p).good u) ∈
      coupledDomain geometry sign p ∩ {z | signedHeight sign z <
        (geometry.room sign p).good z.re + (geometry.room sign p).collarWidth z.re} := by
  have hpStart : (geometry.room sign p).start < u := by
    rw [geometry.common_start]
    exact hu
  obtain ⟨hroom, hheight, hside⟩ := goodContour_mem_room geometry sign p hpStart
  have hre : (atHeight sign u ((geometry.room sign p).good u)).re = u := by simp [atHeight]
  refine ⟨⟨p, le_rfl, hroom, ?_⟩, ?_⟩
  · simpa only [lt_self_iff_false, ite_false, hre, hheight] using hside
  · change signedHeight sign (atHeight sign u ((geometry.room sign p).good u)) < _
    rw [hre, hheight]
    exact lt_add_of_pos_right _ ((geometry.room sign p).collar_positive u hpStart)

end Hilbert16.PackageProofs.TerminalIsolation
