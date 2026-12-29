import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.BoundedCriterion
import Hilbert16.CleanRoom.Calculus.CanonicalStart
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.Calculus.StartCertificate
/-! # The start from the canonical list is positive

A raw expression whose real values are locally uniformly bounded near the anchored ordinary point is positive
(`04-calculus.tex:205–207,557–567`): `positive_of_local_bound`, with the leading separation of a datum. The new scalar
of the start has the value of the field on its real room, and both lie on the same root frame, so a regime of the new
scalar is a regime of the field with the same points (`regimeOfShared`, from `realScaleFunction_eq_at` and
`realBackgroundFunction_eq_at`). A positive field with a datum converges at its regimes (`limit_of_positive`,
`limit_at_anchors`), so the value is bounded along every regime of the new scalar and, by `ordinary_box`, on an ordinary
ball along one of them (`positive_of_sameFrame`). So the start of a positive field is positive
(`CanonicalList.rootStart_positive`, `CanonicalList.certificateStart_positive`).
Source: `04-calculus.tex:197–207,557–615,1107–1144`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.LocalElimination Hilbert16.TerminalAtlas Hilbert16.OneRateLayers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two cores with the same logarithms and the same real lift at a point of both real rooms have the same scales
there. -/
theorem realScaleFunction_eq_at (C D : PacketCore Tag F n b) (hlog : D.logarithm = C.logarithm)
    {y : Space (n + k)} (hlift : D.realLift y = C.realLift y) (hC : y ∈ C.realDomain) (hD : y ∈ D.realDomain) :
    D.realScaleFunction y = C.realScaleFunction y := by
  have hband : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  rw [D.realScale_identity y hD i, C.realScale_identity y hC i]
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.logarithm true C.firstBand i) (C.realLift y)
      (fun j => (y j : ℂ)), s.value = (D.realLogarithm y hD i).value := by
    rw [← hlog, ← hband, ← hlift]
    exact ⟨D.realLogarithm y hD i, rfl⟩
  have heq : s.value = (C.realLogarithm y hC i).value :=
    (C.logarithm true C.firstBand i).overlap s.representative
      (C.realLogarithm y hC i).representative
      (s.same_lift.trans (C.realLogarithm y hC i).same_lift.symm)
      ⟨s.contains, (C.realLogarithm y hC i).contains⟩
  rw [← hs, heq]

/-- Two cores with the same backgrounds and the same real lift at a point of both real rooms have the same real
backgrounds there. -/
theorem realBackgroundFunction_eq_at (C D : PacketCore Tag F n b) (hbackground : D.background = C.background)
    {x : Space (n + k)} (hlift : D.realLift x = C.realLift x) (hC : x ∈ C.realDomain) (hD : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x := by
  have hband : D.firstBand = C.firstBand := Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)
  funext i
  obtain ⟨s, hs⟩ : ∃ s : RepresentativeAt (C.background true C.firstBand i) (C.realLift x)
      (fun j => (x j : ℂ)), s.value = (D.realBackground x hD i).value := by
    rw [← hbackground, ← hband, ← hlift]
    exact ⟨D.realBackground x hD i, rfl⟩
  have heq : s.value = (C.realBackground x hC i).value :=
    (C.background true C.firstBand i).overlap s.representative
      (C.realBackground x hC i).representative
      (s.same_lift.trans (C.realBackground x hC i).same_lift.symm)
      ⟨s.contains, (C.realBackground x hC i).contains⟩
  exact congrArg Complex.re ((D.realBackground_identity x hD i).symm.trans
    (hs.symm.trans (heq.trans (C.realBackground_identity x hC i))))

/-- A regime of a core is a regime of a core with the same logarithms and backgrounds and the same real lifts at its
points, when its points lie in the second real room. -/
def regimeOfShared (C D : PacketCore Tag F n b) (W : PacketRegimeWitness C) (hlog : D.logarithm = C.logarithm)
    (hbackground : D.background = C.background) (hlift : ∀ q, D.realLift (W.point q) = C.realLift (W.point q))
    (inside : ∀ q, W.point q ∈ D.realDomain) : PacketRegimeWitness D where
  point := W.point
  admissible := inside
  ordinary_converges := W.ordinary_converges
  flag := W.flag
  flag_saturated := W.flag_saturated
  flag_scale := by
    intro q i
    rw [← D.realScale_identity _ (inside q),
      realScaleFunction_eq_at C D hlog (hlift q) (W.admissible q) (inside q),
      C.realScale_identity _ (W.admissible q)]
    exact W.flag_scale q i
  flag_background := by
    intro q i
    rw [D.realBackground_identity]
    change W.flag.background q i = D.realBackgroundFunction (W.point q) i
    rw [realBackgroundFunction_eq_at C D hbackground (hlift q) (W.admissible q) (inside q)]
    have hw := W.flag_background q i
    rw [C.realBackground_identity] at hw
    exact hw

/-- A field with a datum, on the frame of a positive field with a datum, with its value on a real room inside the
field's, is positive. Source: `04-calculus.tex:197–207,557–615`. -/
theorem positive_of_sameFrame (X P : RealPacketField Tag F n b) (D : PacketData X.core)
    (hlog : X.core.logarithm = P.core.logarithm) (hbackground : X.core.background = P.core.background)
    (hlift : ∀ x ∈ X.core.realDomain, X.core.realLift x = P.core.realLift x)
    (room : X.core.realDomain ⊆ P.core.realDomain) (value : EqOn X.value P.value X.core.realDomain)
    (B : PacketRegimeWitness X.core) (law : ComplexDatumLaw P.core) (pos : P.Positive) : X.Positive := by
  obtain ⟨lim⟩ := limit_of_positive P law pos
  let z := Germ.value ((P.core.tree.array true).coeff 0 : Germ (𝓝 b) ℂ)
  have same : PacketRestriction P.core P.core :=
    ⟨rfl, rfl, rfl, rfl, subset_rfl, fun R => ⟨R, R.refines_refl, fun T => Eventually.of_forall T.point_admissible⟩⟩
  have pay (W : PacketRegimeWitness X.core) : ∀ᶠ q in atTop, |X.value (W.point q)| ≤ ‖z‖ + 1 := by
    let W' := regimeOfShared X.core P.core W hlog.symm hbackground.symm
      (fun q => (hlift _ (W.admissible q)).symm) (fun q => room (W.admissible q))
    have conv := limit_at_anchors (P := P) (A := W') same lim true
    filter_upwards [conv.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))] with q hq
    rw [value (W.admissible q), ← Real.norm_eq_abs, ← Complex.norm_real]
    exact le_of_lt hq
  obtain ⟨r, hr, all⟩ := ordinary_box B (fun x => |X.value x| ≤ ‖z‖ + 1) pay
  exact positive_of_local_bound X B ⟨r, ‖z‖ + 1, hr, by positivity, all⟩ fun nonzero => realLeadingSeparation D nonzero

namespace CanonicalList

open Hilbert16.CleanRoom.Joint Hilbert16.CleanRoom.JointGrowth

variable {C : RealFlagCoordinates F n b}

end CanonicalList

end Hilbert16.CleanRoom
