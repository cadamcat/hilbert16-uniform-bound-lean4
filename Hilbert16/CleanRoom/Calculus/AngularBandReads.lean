import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.ChartCarried
/-! # Angular estimates read at the clear points of a band

The angular law of one scalar evaluates it on every family of its working request, in rooms with
narrower collars. A point of a usable band which lies above the good contour of the previous band stays
in the band under every such narrowing. At these points beyond a common threshold the zero-prefix raw of
the band has a representative at the retained determination with bounded ordinary jets, close to those of
the limiting coefficient, and with jets smaller than every power of the earliest free scale in them. Above
the good contour of the band itself the next raw is read as well, up to an exponentially small error.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,197–205,494–605`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}

/-- A point of a usable band after the cut, on or above the real axis, which lies above the good contour
of the previous band. Source: `02-flags.tex:581–634`; `03-separation.tex:115–130`. -/
structure ClearPoint {W : PacketRequest m n k b} (T : PacketTest F n b W) (sign : Bool) (j : Fin m) (z : ℂ) :
    Prop where
  past : T.workingAnchor - W.backstep < z.re
  upward : 0 ≤ signedHeight sign z
  usable : z ∈ usablePacketBand T sign j
  above : ∀ h : 0 < j.val, (T.geometry.room sign ⟨j.val - 1, by omega⟩).good z.re < signedHeight sign z

/-- The estimates of one zero-prefix raw at a representative. -/
structure BandRead (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (M weight ε : ℝ) (logs : Fin k → ℝ)
    {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y) : Prop where
  ordinary : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y‖ ≤ M
  close : ∀ word ∈ R.derivatives, OrdinaryDerivativeWord word →
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) Y‖ ≤ ε
  free : ∀ word ∈ R.derivatives, ∀ l : Fin k, EarliestFreeDerivative (F := F) word l → j ≤ F.freeNode l →
    Real.exp (weight * logs l) *
      ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y‖ ≤ ε

/-- The next zero-prefix raw, or the limiting coefficient after the last band, at the same point. -/
structure BandSeam (K : PacketCore Tag F n b) (R : PacketRequest m n k b) (error : ℝ) (lift : Bool → Fin m → Tag)
    {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    (r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y) : Prop where
  next : ∀ h : j.val + 1 < m, ∃ r' : RepresentativeAt (K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩)
      (lift sign ⟨j.val + 1, h⟩) Y, ∀ word ∈ R.derivatives,
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word ((K.raw sign ⟨(⟨j.val + 1, h⟩ : Fin m).castSucc, 0⟩).value r'.representative) Y‖ ≤
        error
  last : j.val + 1 = m → ∀ word ∈ R.derivatives,
    ‖complexIndependentJet word ((K.raw sign ⟨j.castSucc, 0⟩).value r.representative) Y -
      complexIndependentJet word (ordinaryCoefficientExtension (K.coefficient true 0).value) Y‖ ≤ error

/-- The estimates of a raw for the words of one request hold for the words of a request with fewer words. -/
theorem BandRead.ofWords {R R' : PacketRequest m n k b} (words : R'.derivatives ⊆ R.derivatives) {M weight ε : ℝ}
    {logs : Fin k → ℝ} {sign : Bool} {j : Fin m} {tag : Tag} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) tag Y} (read : BandRead K R M weight ε logs r) :
    BandRead K R' M weight ε logs r :=
  ⟨fun word mem => read.ordinary word (words mem), fun word mem => read.close word (words mem),
    fun word mem => read.free word (words mem)⟩

/-- The seam of a raw for the words of one request holds for the words of a request with fewer words. -/
theorem BandSeam.ofWords {R R' : PacketRequest m n k b} (words : R'.derivatives ⊆ R.derivatives) {error : ℝ}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {Y : ComplexSpace (n + k)}
    {r : RepresentativeAt (K.raw sign ⟨j.castSucc, 0⟩) (lift sign j) Y} (seam : BandSeam K R error lift r) :
    BandSeam K R' error lift r :=
  ⟨fun h => let ⟨r', near⟩ := seam.next h; ⟨r', fun word mem => near word (words mem)⟩,
    fun last word mem => seam.last last word (words mem)⟩

/-- A clear point stays in the usable band of every response of the family which keeps its joins and whose rooms have
started, and a point above the own good contour is on the fringe of the response.
Source: `03-separation.tex:91–130`; `04-calculus.tex:93–122`. -/
theorem ClearPoint.narrow {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A seed) {i : ι} {sign : Bool}
    {j : Fin m} {z : ℂ} (clear : ClearPoint (A.test i) sign j z)
    (started : ∀ sign j, ((O.family.test i).geometry.room sign j).start < z.re)
    (keeps : O.KeepsJoins) :
    z ∈ usablePacketBand (O.family.test i) sign j ∧
      (((A.test i).geometry.room sign j).good z.re < signedHeight sign z →
        z ∈ ((O.family.test i).geometry.room sign j).fringe) := by
  let G := (O.family.test i).geometry
  let H := (A.test i).geometry
  have old (l : Fin m) : (H.room sign l).start < z.re := by
    rw [H.common_start sign l, ← H.common_start sign j]
    exact clear.usable.1.1
  have same (l : Fin m) := O.contours i sign l z.re (started sign l) (old l)
  have below : signedHeight sign z ≤ (G.room sign j).side z.re := by
    rw [(same j).2]
    exact clear.usable.2
  have order := (G.room sign j).ordered z.re (started sign j)
  have width := (G.room sign j).side_positive z.re (started sign j)
  have low : (G.room sign j).lower z.re < signedHeight sign z := by
    by_cases root : j.val = 0
    · have h := (G.root_ray j root sign z.re (started sign j)).2.1
      have zero : signedHeight sign ((z.re : ℝ) : ℂ) = 0 := by cases sign <;> simp [signedHeight]
      rw [zero, Complex.ofReal_re] at h
      exact h.trans_le clear.upward
    · have h0 : 0 < j.val := Nat.pos_of_ne_zero root
      have edge := G.entering_boundary sign j h0 z.re ((G.common_start sign j) ▸ started sign j)
      have collar := (G.room sign ⟨j.val - 1, by omega⟩).collar_positive z.re (started sign _)
      have above := clear.above h0
      rw [← keeps.2 i sign ⟨j.val - 1, by omega⟩ z.re (started sign _) (old _)] at above
      rw [edge]
      linarith
  have inside : z ∈ (G.room sign j).domain := ⟨started sign j, low, by linarith [order.2.2]⟩
  refine ⟨⟨inside, below⟩, fun high => ⟨inside, ?_, below⟩⟩
  have collar := (G.room sign j).collar_positive z.re (started sign j)
  rw [← keeps.2 i sign j z.re (started sign j) (old j)] at high
  linarith

/-- An evaluation of a raw supplies a representative at a given determination and input.
Source: `04-calculus.tex:95–109`. -/
theorem _root_.Hilbert16.Blueprint.LiftedEvaluation.representative_at {d : ℕ} {g : LiftedFunction Tag d} {domain : Set ℂ}
    {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g domain input) {z : ℂ} (inside : z ∈ domain) {tag : Tag}
    (lift : E.lift = tag) {Y : ComplexSpace d} (place : input z = Y) :
    ∃ r : RepresentativeAt g tag Y, ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) Y := by
  subst place lift
  obtain ⟨V, r, _, hit, same, read⟩ := E.locally_represented z inside
  exact ⟨⟨r, (read z ⟨hit, inside⟩).1, same⟩, (read z ⟨hit, inside⟩).2⟩

end Hilbert16.CleanRoom
