import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowOfBandReads
/-! # The complete real-column range of an analytic window

A controlled family supplies the band reads after a fixed lead. Reads on the initial fixed window about
the working anchor fill the earlier points, using the same chart marks and owning seams.
Source: `04-calculus.tex:40–77,197–205,540–605,623–640`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R : PacketRequest m n k b}

/-- One read on an analytic window, including the seam wherever the point belongs to the owning fringe. -/
abbrev WindowBandRead (H : RegularOperation A B) (T : PacketTest F n b O) (R : PacketRequest m n k b)
    (e : Fin s) (M : ℝ) (marks : Bool → Fin m → Tag) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  ∃ rep : RepresentativeAt ((A.core e).raw sign ⟨j.castSucc, 0⟩) (marks sign j) (T.input z),
    BandRead (A.core e) R M 0 (min (admissionBall H / 8) 1) (fun q => T.path.referenceLog (F.freeNode q) z.re) rep ∧
    (z ∈ (T.geometry.room sign j).fringe → BandSeam (A.core e) R (min (admissionBall H / 8) 1) marks rep)

end Hilbert16.CleanRoom.PositiveAnalytic
