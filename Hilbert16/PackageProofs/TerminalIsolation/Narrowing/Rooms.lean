import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
/-!
# A narrower last collar with the same band rooms

The last collar is reduced to its positive quadratic lower bound. The
ordinary domains, good contours and all earlier collars remain the same.
Source: 02-flags.tex:581–634; 03-separation.tex:1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

def terminalCollarLowerBound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) : ℝ :=
  geometry.epsilon p /
    (geometry.constant * (max (1 / geometry.constant) (P.rate p u)) ^ 2)

theorem continuous_terminalCollarLowerBound {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) :
    Continuous (terminalCollarLowerBound geometry p) := by
  unfold terminalCollarLowerBound
  have hrate : Continuous (P.rate p) := (P.referenceLog_smooth p).continuous_deriv (by simp)
  have hmax : Continuous (fun u => max (1 / geometry.constant) (P.rate p u)) :=
    continuous_const.max hrate
  refine continuous_const.div (continuous_const.mul (hmax.pow 2)) ?_
  intro u
  have hconstant : 0 < geometry.constant := geometry.constant_positive
  have hinv : 0 < 1 / geometry.constant := one_div_pos.mpr hconstant
  have hmax_pos : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hinv (le_max_left _ _)
  exact ne_of_gt (mul_pos hconstant (sq_pos_of_pos hmax_pos))

theorem terminalCollarLowerBound_eq {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalCollarLowerBound geometry p u =
      geometry.epsilon p / (geometry.constant * (P.rate p u) ^ 2) := by
  unfold terminalCollarLowerBound
  have href := geometry.reference_positive sign p p u hu
  have hrate := geometry.real_rate_bounds sign p p u hu
  have hinv : 1 / geometry.constant ≤ P.rate p u := by
    calc
      1 / geometry.constant ≤ P.referenceLog p u / geometry.constant :=
        div_le_div_of_nonneg_right (le_of_lt href) (le_of_lt geometry.constant_positive)
      _ ≤ P.rate p u := hrate.1
  rw [max_eq_right hinv]

theorem terminalCollarLowerBound_pos {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m) (u : ℝ) :
    0 < terminalCollarLowerBound geometry p u := by
  unfold terminalCollarLowerBound
  have hc : 0 < geometry.constant := geometry.constant_positive
  have hinv : 0 < 1 / geometry.constant := one_div_pos.mpr hc
  have hmax : 0 < max (1 / geometry.constant) (P.rate p u) :=
    lt_of_lt_of_le hinv (le_max_left _ _)
  exact div_pos (geometry.epsilon_positive p) (mul_pos hc (sq_pos_of_pos hmax))

theorem terminalCollarLowerBound_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (sign : Bool) (p : Fin m)
    {u : ℝ} (hu : (geometry.room sign p).start < u) :
    terminalCollarLowerBound geometry p u ≤ (geometry.room sign p).collarWidth u := by
  rw [terminalCollarLowerBound_eq geometry sign p hu]
  exact geometry.collar_width_lower sign p u hu

def terminalNarrowRoom {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) : BandRoom sign :=
  if hjp : j = p then
    { geometry.room sign j with
      collarWidth := terminalCollarLowerBound geometry j
      collar_positive := fun u _ => terminalCollarLowerBound_pos geometry j u
      collar_small := fun u hu => by
        obtain ⟨hgood, hsmall⟩ := (geometry.room sign j).collar_small u hu
        exact ⟨hgood, (terminalCollarLowerBound_le geometry sign j hu).trans_lt hsmall⟩
      ordered := fun u hu => by
        obtain ⟨h1, h2, h3⟩ := (geometry.room sign j).ordered u hu
        have hle := terminalCollarLowerBound_le geometry sign j hu
        exact ⟨by linarith, by linarith, h3⟩ }
  else geometry.room sign j

theorem terminalNarrowRoom_domain {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).domain = (geometry.room sign j).domain := by
  ext z
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_start {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).start = (geometry.room sign j).start := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_lower {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).lower = (geometry.room sign j).lower := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_good {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).good = (geometry.room sign j).good := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_side {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).side = (geometry.room sign j).side := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_sideWidth {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).sideWidth = (geometry.room sign j).sideWidth := by
  unfold terminalNarrowRoom
  split_ifs <;> rfl

theorem terminalNarrowRoom_collarWidth_le {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : (geometry.room sign j).start < u) :
    (terminalNarrowRoom geometry p sign j).collarWidth u ≤
      (geometry.room sign j).collarWidth u := by
  unfold terminalNarrowRoom
  split_ifs with hjp
  · change terminalCollarLowerBound geometry j u ≤ (geometry.room sign j).collarWidth u
    exact terminalCollarLowerBound_le geometry sign j hu
  · exact le_rfl

theorem terminalNarrowRoom_collar_subset {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).collar ⊆ (geometry.room sign j).collar := by
  intro z hz
  refine ⟨(terminalNarrowRoom_domain geometry p sign j).subset hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    simpa only [terminalNarrowRoom_start] using hz.1.1
  have hle := terminalNarrowRoom_collarWidth_le geometry p sign j hu
  simpa only [terminalNarrowRoom_good] using hz.2.trans_le hle

theorem terminalNarrowRoom_fringe_subset {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geometry : AngularGeometry P) (p : Fin m)
    (sign : Bool) (j : Fin m) :
    (terminalNarrowRoom geometry p sign j).fringe ⊆ (geometry.room sign j).fringe := by
  intro z hz
  refine ⟨(terminalNarrowRoom_domain geometry p sign j).subset hz.1, ?_⟩
  have hu : (geometry.room sign j).start < z.re := by
    simpa only [terminalNarrowRoom_start] using hz.1.1
  have hle := terminalNarrowRoom_collarWidth_le geometry p sign j hu
  have hgood : (geometry.room sign j).good z.re -
      (terminalNarrowRoom geometry p sign j).collarWidth z.re < signedHeight sign z := by
    simpa only [terminalNarrowRoom_good] using hz.2.1
  refine ⟨?_, ?_⟩
  · linarith
  · simpa only [terminalNarrowRoom_side] using hz.2.2

end Hilbert16.PackageProofs.TerminalIsolation
