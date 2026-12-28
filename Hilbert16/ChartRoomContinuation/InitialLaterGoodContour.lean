import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
/-! # The later good contours above an earlier upper boundary -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- An upper boundary lies below every later good contour by the adjacent
band nesting estimates. Source `02-flags.tex:581–619,735–760`. -/
theorem initialSetup_upper_le_later_good
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) (sign : Bool) {j i : Fin m} (order : j < i)
    {u : ℝ} (late : T.S0 < u) : T.upr sign j u ≤ T.good sign i u := by
  have byIndex : ∀ l : ℕ, ∀ h : l < m, j.val < l →
      T.upr sign j u ≤ T.good sign ⟨l, h⟩ u := by
    intro l
    induction l with
    | zero =>
        intro h smaller
        omega
    | succ l ih =>
        intro h smaller
        have prevBound : l < m := by omega
        let prev : Fin m := ⟨l, prevBound⟩
        let next : Fin m := ⟨l + 1, h⟩
        have adjacent : T.upr sign prev u ≤ T.good sign next u :=
          (T.upr_le_next compatible sign prev h late).trans
            (sub_le_self _ (T.cw_pos next late).le)
        by_cases here : j.val = l
        · have eq : prev = j := Fin.ext here.symm
          simpa only [eq] using adjacent
        · have below : j.val < l := by omega
          have previousGood := ih prevBound below
          have prevRoom : T.good sign prev u ≤ T.upr sign prev u :=
            (T.lroot_lt sign prev (show (0 : Fin 4) < 3 by decide) late).le
          exact previousGood.trans (prevRoom.trans adjacent)
  exact byIndex i.val i.isLt order

#print axioms initialSetup_upper_le_later_good

end Hilbert16.FramePolynomial.ChartRoomAssembly
