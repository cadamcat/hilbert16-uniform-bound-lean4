import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.Separation.GoodPhase
/-! # Join collars retained by a narrowed coupled response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

private theorem lower_le_of_domain_subset {sign : Bool} (T S : BandRoom sign)
    (included : S.domain ⊆ T.domain) (u : ℝ) (start : S.start < u) : T.lower u ≤ S.lower u := by
  by_contra! lower
  have ordered := S.ordered u start
  have collar := S.collar_positive u start
  have side := S.side_positive u start
  have gap : S.lower u < S.upper u := by linarith [ordered.1, ordered.2.1, ordered.2.2]
  let v := (S.lower u + min (T.lower u) (S.upper u)) / 2
  have hmin : S.lower u < min (T.lower u) (S.upper u) := lt_min lower gap
  have inS : atHeight sign u v ∈ S.domain := by
    change S.start < (atHeight sign u v).re ∧ S.lower (atHeight sign u v).re <
      signedHeight sign (atHeight sign u v) ∧ signedHeight sign (atHeight sign u v) < S.upper (atHeight sign u v).re
    rw [atHeight_re, signedHeight_atHeight]
    exact ⟨start, by dsimp [v]; linarith, by dsimp [v]; linarith [min_le_right (T.lower u) (S.upper u)]⟩
  have fromT := (included inS).2.1
  change T.lower (atHeight sign u v).re < signedHeight sign (atHeight sign u v) at fromT
  rw [atHeight_re, signedHeight_atHeight] at fromT
  dsimp [v] at fromT
  linarith [min_le_left (T.lower u) (S.upper u)]

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The good collar of an actual response at a join with a following band
lies inside the original good collar. The lower boundary of the following
band records the width, and the good contour is retained.
Source: 03-separation.tex:106–109,114–147,1074–1090; 04-calculus.tex:95–109. -/
theorem FlagPacketResponse.joinCollar_subset (O : FlagPacketResponse A seed)
    (i : ι) (sign : Bool) (j : Fin m) (next : j.val + 1 < m) (keptJoin : j ∈ R.retainedJoins) :
    ((O.family.test i).geometry.room sign j).collar ⊆ ((A.test i).geometry.room sign j).collar := by
  intro z hz
  let T := A.test i
  let S := O.family.test i
  let following : Fin m := ⟨j.val + 1, next⟩
  have pastS : S.geometry.commonStart < z.re := S.geometry.common_start sign j ▸ hz.1.1
  have original := O.domain_subset i sign j hz.1
  have pastT : T.geometry.commonStart < z.re := T.geometry.common_start sign j ▸ original.1
  have start : (S.geometry.room sign following).start < z.re :=
    (S.geometry.common_start sign following).symm ▸ pastS
  have lower := lower_le_of_domain_subset (T.geometry.room sign following) (S.geometry.room sign following)
    (O.domain_subset i sign following) z.re start
  have positive : 0 < following.val := by dsimp [following]; omega
  have previous : (⟨following.val - 1, by omega⟩ : Fin m) = j := Fin.ext rfl
  have boundaryT := T.geometry.entering_boundary sign following positive z.re pastT
  have boundaryS := S.geometry.entering_boundary sign following positive z.re pastS
  rw [previous] at boundaryT boundaryS
  have good := (O.contours i sign j z.re hz.1.1 original.1).1.2 keptJoin
  have width : (S.geometry.room sign j).collarWidth z.re ≤ (T.geometry.room sign j).collarWidth z.re := by
    rw [boundaryT, boundaryS, good] at lower
    linarith
  refine ⟨original, ?_⟩
  change |signedHeight sign z - (T.geometry.room sign j).good z.re| < (T.geometry.room sign j).collarWidth z.re
  rw [← good]
  exact hz.2.trans_le width

#print axioms FlagPacketResponse.joinCollar_subset

end Hilbert16.CleanRoom
