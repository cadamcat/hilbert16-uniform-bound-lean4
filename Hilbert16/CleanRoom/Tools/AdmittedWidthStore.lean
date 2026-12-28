import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.AdmittedReplay
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedZeroSection
import Hilbert16.CleanRoom.Tools.EmbeddedQuietStore
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.RetestFormulaAfterQuietStore
/-! # A realization which stores its width

A realization may store the unit or the whole of a regular width with a
moderate unit: the stored chart replays the same calculation, its further
stores still store widths, and its cuts and its first chart are unchanged.
Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- An admitted chart stays admitted after storing the unit or the whole of
a regular width with a moderate unit. -/
theorem Admitted.storeRight {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (adm : p.Admitted sub) (w : StageWidth D) (regular : w.Regular D) (paid : w.moderateUnit D)
    {f : PacketFormula (D.d+1) D.n D.m D.k} (hf : f = w.unit ∨ f = w.formula)
    (admF : Stage.wellFormed D.slots D.anchors f) (ok : (D.history.packet f).isSome)
    (pos : ((D.history.packet f).get ok).Positive) (can : Stage.canStore D.slots D.anchors f ok) :
    (p.storeRight f admF ok pos can).Admitted (sub ∘ storeClock f ok can) := by
  have earlier : D.Earlier (rightStored f admF ok pos can) :=
    (Endpoint.at_last_step (D.history.absorb_path f admF ok pos can)).choose
  have ins : (rightStored f admF ok pos can).instructions = D.instructions ++ [.absorb f] :=
    D.history.absorb_instructions f admF ok pos can
  have widths : (p.storeRight f admF ok pos can).ExtraStoresWidths := by
    intro c hc d n' m' k' g hg name
    rcases earlier.path_mem_of_append ins hc with ⟨c',hc',hb,hi⟩ | ⟨hb,hi⟩ | hi
    · apply Position.storesWidth_of_same hb hi
      apply adm.widths c' hc' g (hi.trans hg)
      rintro ⟨j,hj⟩
      exact name ⟨j,hj⟩
    · rcases c with ⟨b₀,i₀,f₀,s₀⟩
      simp only at hb hi
      subst hb
      rcases hf with e | e
      · subst e
        exact ⟨w,regular,paid,Or.inl hi⟩
      · subst e
        exact ⟨w,regular,paid,Or.inr hi⟩
    · simp at hi
  have prim : ∃ (g : Retention E.first (rightStored f admF ok pos can).first) (a : ℕ → ℕ),
      g.Primitive a ∧ (p.storeRight f admF ok pos can).sameInsertion g := by
    rw [rightStored_first f admF ok pos can]
    exact adm.primitive
  exact ⟨⟨adm.passive,p.storeRight_sameStage f admF ok pos can adm.stage,
    adm.room.storeRight f admF ok pos can,storeRight_backgroundSeries admF ok pos can adm.background,
    adm.steps.storeRight f admF ok pos can,fun a => adm.hits (storeClock f ok can a),prim⟩,
    widths,adm.cuts,adm.slice.of_first_eq (rightStored_first f admF ok pos can).symm⟩

#print axioms Admitted.storeRight

end Hilbert16.CleanRoom.Retention
