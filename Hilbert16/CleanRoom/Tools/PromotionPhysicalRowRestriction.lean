import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.PromotionPassiveRows
import Hilbert16.CleanRoom.Tools.PromotionSectionPassiveRows
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed physical passive rows on the lower section

The physically calibrated numerical plan fixes the added ordinary
row germs. The refined parent realizes those germs, and projecting
its last ordinary coordinate preserves them on the lower section.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:593–605,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J K : Endpoint source} (R : FloorPlan I)
  {Y : Fin (I.d+1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

private theorem transport_row {Tag : Type} {m n k e e' : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {i : Fin m} {f : Space e → ℝ} (same : e' = e)
    (an : AnalyticAt ℝ f 0) (row : RowAlong C e f i) :
    ∃ g : Space e' → ℝ, HEq g f ∧ AnalyticAt ℝ g 0 ∧ RowAlong C e' g i := by
  subst e'
  exact ⟨f,HEq.rfl,an,row⟩

/-- The selected lower section realizes the very same added passive
row as the physical numerical reference, with the dimensions of its
passive coordinate block identified. -/
theorem physical_row_on_section (rows : Rows R.extension (fun _ _ => True))
    (added : R.addedRows (Y 0).core) (t : ℕ → ℕ) (ht : StrictMono t)
    (h : SectionOf (H.endpoint.selectAnchors t ht) K)
    (hm : K.m = R.extension.scaleCount) (size : K.n-J.n = R.extension.ordinaryCount-I.n)
    (i : Fin K.m) (fresh : Fin.cast hm i ∉ range R.extension.oldNode)
    (dep : Fin.cast hm i ∉ range R.extension.signature.freeNode) :
    ∃ (f : Space (K.n-J.n) → ℝ) (g : Space (R.extension.ordinaryCount-I.n) → ℝ),
      AnalyticAt ℝ f 0 ∧ AnalyticAt ℝ g 0 ∧ HEq f g ∧
      (∀ᶠ u in 𝓝 R.extension.flag.ordinaryLimit, ∀ z, Fin.append u z ∈ R.extension.flag.chart →
        R.extension.flag.backgroundValue (Fin.cast hm i) (Fin.append u z) = g (additions R.extension u)) ∧
      ∀ W : PacketRegimeWitness K.field.core, ∀ᶠ a in atTop,
        K.field.core.realBackgroundFunction (W.point a) i =
          f (fun j => W.point a (Fin.castAdd K.k (Fin.castLE (Nat.sub_le K.n J.n) j))) := by
  obtain ⟨g,an,values,_⟩ := rows (Fin.cast hm i) fresh dep
  have actual := rowAlong_of_addedRows added (Fin.cast hm i) fresh dep g an values
  have upper : RowAlong (H.endpoint.selectAnchors t ht).field.core (R.extension.ordinaryCount-I.n) g (Fin.cast hm i) := by
    refine ⟨Nat.sub_le _ _,?_⟩
    intro W
    exact actual W
  have bound : R.extension.ordinaryCount-I.n ≤ K.n := size ▸ Nat.sub_le K.n J.n
  obtain ⟨j,eq,row⟩ := h.passive_row bound (Fin.cast hm i) upper
  have eq' : j = i := Fin.ext eq
  subst j
  obtain ⟨f,same,an',row'⟩ := transport_row size an row
  exact ⟨f,g,an',an,same,values,row'.choose_spec⟩

#print axioms physical_row_on_section

end Hilbert16.CleanRoom.FloorPlan
