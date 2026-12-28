import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedStoredLift
import Hilbert16.CleanRoom.Tools.ComposedStart
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StartClockCongr
import Hilbert16.CleanRoom.Tools.StoredSelectedComparison
import Hilbert16.CleanRoom.Tools.TraceMaps
/-! # The comparison of the physical prefix with the stored replay

The start of the physical prefix at the active chart, followed by the
replay of the active block on an admitted chart and the store of the width
with its selection, is a start on the composed clock. Along its admitted
regimes it reads the physical inputs of the replayed block exactly as the
physical prefix does.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,636–673,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A weaker local relation holds along the same admitted regimes. -/
theorem AlongFree.weaken {E D : Endpoint source} {g : Retention E D}
    {test test' : Space (D.n+D.k) → Prop} (h : g.AlongFree test) (imp : ∀ z, test z → test' z) :
    g.AlongFree test' := by
  intro W
  filter_upwards [h W] with a near adm
  exact (near adm).mono imp

set_option backward.isDefEq.respectTransparency false in
/-- The physical prefix followed by the stored replay, both weak closed
starts: a start on the composed clock, reading the physical inputs of the
replayed block. -/
theorem stored_lift_comparison
    {X U W W' J K : Endpoint source} (hXU : X.Earlier U) (old : W.Earlier W') (new : J.Earlier K)
    (Qret : Retention X W) (g : Retention U W')
    (galong : g.AlongFree (fun y => Qret.project (W.inputAt W' old y) = X.inputAt U hXU (g.project y)))
    (p : Retention W J) (out : Retention W' K) {sub : ℕ → ℕ} (adm : out.Replays sub)
    {is js : List Instruction} (trace : p.Trace out is js)
    (f : PacketFormula (K.d+1) K.n K.m K.k) (admitted : Stage.wellFormed K.slots K.anchors f)
    (ok : (K.history.packet f).isSome) (pos : ((K.history.packet f).get ok).Positive)
    (can : Stage.canStore K.slots K.anchors f ok) {t : ℕ → ℕ} (ht : StrictMono t)
    (admission : g.AdmitsThrough ((out.storeRight f admitted ok pos can).selectRight ht)) :
    (g.compose ((out.storeRight f admitted ok pos can).selectRight ht)).AlongFree (fun x =>
      (Qret.compose p).project (J.inputAt K new x) =
        X.inputAt U hXU ((g.compose ((out.storeRight f admitted ok pos can).selectRight ht)).project x)) := by
  let out' := (out.storeRight f admitted ok pos can).selectRight ht
  have match' : out'.MatchesAlongFree := MatchesAlongFree.selectRight (adm.room.storeRight f admitted ok pos can) ht
  have maps : out.AlongFree (fun x => p.project (J.inputAt K new x) = W.inputAt W' old (out.project x)) :=
    trace.maps old new
  have maps' : out'.AlongFree (fun x => p.project (J.inputAt K new x) = W.inputAt W' old (out'.project x)) :=
    AlongFree.selectRight (AlongFree.storeRight f admitted ok pos can maps) ht
  refine (galong.compose maps' match' admission).weaken ?_
  rintro x ⟨h₂,h₁⟩
  rw [compose_project,Function.comp_apply,compose_project,Function.comp_apply,h₂,h₁]

#print axioms AlongFree.weaken
#print axioms stored_lift_comparison

end Hilbert16.CleanRoom.Retention
