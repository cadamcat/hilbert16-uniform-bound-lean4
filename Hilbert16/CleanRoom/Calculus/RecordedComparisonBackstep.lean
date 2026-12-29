import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
/-! # Comparison after reserving a longer backstep
Source: `03-separation.tex:91–112`; `04-calculus.tex:34–77,223–241,825–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P}
  {weight : ℝ} {G : SheetGraph X L weight} {Q O : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b O ι} {V : Set (Space n)}
  {N broad M r : ℕ} {ρ radius C p lead : ℝ}

/-- At the reading cut the actual source box lies in the wide branch source
used to construct the sheets. -/
theorem comparisonSheetCoverage_at_cut {B : ControlledPacketTests F b Q ι} {H : RateThreshold m} :
    G.ComparisonSheetCoverage B V (productSet G.box (farFree F G.level)) H 0 := by
  intro i sign j z point
  have cut := (B.test i).cut_lt_re_of_mem_room point.usable.1
  have inside := point.inside
  rw [G.source] at inside
  exact ⟨by simpa only [add_zero] using cut.le, ⟨inside.1, inside.2.2⟩⟩

end Hilbert16.CleanRoom.SheetGraph
