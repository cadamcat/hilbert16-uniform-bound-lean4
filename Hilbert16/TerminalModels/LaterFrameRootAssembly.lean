import Hilbert16.Blueprint.Subdivision.Covers.RootStateRoom
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.TerminalModels.LaterFrameBasic
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.Pending.LaterFrameSubdivision
import Hilbert16.TerminalModels.RootChartSplit
/-! # Later frames for regular simple-root boxes

The prepared box is split, before any later tolerance, into a nozero part
and root charts with narrow state windows; each has a later frame.
Source: 09-subdivision.tex:50–67,115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A prepared simple-root box has one frame before every later tolerance: a
nozero part away from the root, and root charts cut into a thin simple-root
core and nozero state shells rescaled by their distance from the root, on
the all-small cut and on narrow contact bins.
Source: 09-subdivision.tex:115–145 (contact bins), 365–401 (root chart fixed
before the profile smallness). -/
theorem prepared_root_box_later_frame {P : ScalarIdentityPiece A} {ε : ℝ} (hε : 0 < ε)
    (R : PreparedRootBox P ε) : HasLaterFrame P ε := by
  obtain ⟨D, hD⟩ := prepared_root_box_split hε R
  exact hasLaterFrame_of_subdivision D hD

/-- A regular simple-root box (state room and definable parameter-only data)
has one frame before every later tolerance.
Source: 09-subdivision.tex:50–67,365–401. -/
theorem root_box_later_frame_of_state_room {P : ScalarIdentityPiece A} {ε : ℝ}
    (hε : 0 < ε) (N : TerminalBoxForm P ε) (hatlas : P.HasLiteralChartAtlas)
    (root : Space a → Space N.profiles.count → ℝ) {c : ℝ} (hc : 0 < c)
    (hroot : RootBounds N root c)
    (hroom : ScalarRootProfileRoom P N.profiles N.factor root c)
    (hstate : N.RootStateRoom root c)
    (hord : ∀ k, GloballySubanalyticOn univ (fun p => N.factor.ordinary p k))
    (hcoef : ∀ j, GloballySubanalyticOn univ (fun p => N.profiles.coefficient j p))
    (hzero : GloballySubanalyticOn univ (fun p => root p 0)) : HasLaterFrame P ε :=
  prepared_root_box_later_frame hε
    ⟨N, hatlas, root, c, hc, hroot, hroom, hstate, hord, hcoef, hzero⟩

end Hilbert16.TerminalModels
