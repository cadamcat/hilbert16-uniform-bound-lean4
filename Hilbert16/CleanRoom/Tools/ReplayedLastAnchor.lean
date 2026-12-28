import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
/-! # The last ordinary anchor through passive comparisons

A passive comparison puts the old ordinary inputs behind its passive
block, so the last ordinary input of the later chart reads the last
ordinary input of the earlier one. Along two comparisons with exact hits,
the last ordinary anchor of the end is the last ordinary anchor of the
start at the composed clock.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The last ordinary input of a passive comparison is read at the last
ordinary input of the compared chart. -/
theorem Retention.project_last {E D : Endpoint source} (p : Retention E D) (pass : p.Passive)
    {a : ℕ} (dimE : E.n = a+1) (x : Space (D.n+D.k)) (i : Fin D.n) (hi : i.val + 1 = D.n) :
    x (Fin.castAdd D.k i) = p.project x (Fin.castAdd E.k (Fin.cast dimE.symm (Fin.last a))) := by
  have le : E.n ≤ D.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  simp only [Retention.project,Fin.append_left]
  congr 2
  apply Fin.ext
  rw [pass.1]
  simp only [Fin.val_cast,Fin.val_last]
  omega

/-- Along two passive comparisons with exact hits, the last ordinary anchor
of the end is that of the start at the composed clock. -/
theorem Retention.last_anchor_of_hits {U W K : Endpoint source} {g : Retention U W} {out : Retention W K}
    {s sub : ℕ → ℕ} (hg : g.SameStage s) (pg : g.Passive) (hout : out.SameStage sub) (pout : out.Passive)
    {a : ℕ} (dimU : U.n = a+1) :
    ∀ᶠ c in atTop, ∀ i : Fin K.n, i.val + 1 = K.n →
      K.anchors.point c (Fin.castAdd K.k i) =
        U.anchors.point (s (sub c)) (Fin.castAdd U.k (Fin.cast dimU.symm (Fin.last a))) := by
  have leUW : U.n ≤ W.n := by simpa using Fintype.card_le_of_embedding g.ordinary
  have dimW : W.n = (W.n - 1)+1 := by omega
  filter_upwards [hout.2.1,hout.1.tendsto_atTop.eventually hg.2.1] with c hc hgc i hi
  rw [out.project_last pout dimW (K.anchors.point c) i hi,hc,
    g.project_last pg dimU (W.anchors.point (sub c)) (Fin.cast dimW.symm (Fin.last (W.n-1)))
      (by simp only [Fin.val_cast,Fin.val_last]; omega),hgc]

#print axioms Retention.project_last
#print axioms Retention.last_anchor_of_hits

end Hilbert16.CleanRoom
