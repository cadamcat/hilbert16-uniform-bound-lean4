import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Exchanging the middle two factors in a split-word product -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint

private def wordConvolution {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) : ℂ :=
  ((wordSplits word).map fun uv => f uv.1 * g uv.2).sum

private theorem wordConvolution_cons {d : ℕ}
    (f g : List (ComplexDerivativeSlot d) → ℂ)
    (slot : ComplexDerivativeSlot d) (word : List (ComplexDerivativeSlot d)) :
    wordConvolution f g (slot :: word) =
      wordConvolution (fun u => f (slot :: u)) g word +
        wordConvolution f (fun v => g (slot :: v)) word := by
  simp [wordConvolution, wordSplits, List.map_append, List.sum_append,
    List.map_map, Function.comp_def]

private theorem wordConvolution_add_left {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    wordConvolution (fun u => f u + g u) h word =
      wordConvolution f h word + wordConvolution g h word := by
  unfold wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, add_mul]
      dsimp at ih
      simp only [add_mul] at ih
      rw [ih]
      ring

private theorem wordConvolution_add_right {d : ℕ}
    (f g h : List (ComplexDerivativeSlot d) → ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    wordConvolution f (fun u => g u + h u) word =
      wordConvolution f g word + wordConvolution f h word := by
  unfold wordConvolution
  generalize hL : wordSplits word = L
  clear hL
  induction L with
  | nil => simp
  | cons uv tail ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      dsimp at ih
      simp only [mul_add] at ih
      rw [ih]
      ring

/- Source: 04-calculus.tex:299–309.
Introduce the split-word convolution locally. Its value at slot::word is
conv(shift left,right)+conv(left,shift right), from wordSplits' recursion.
Induct on word generalizing all four functions. Expand the four possible
placements of the head slot on both sides and use the induction hypothesis
for each shifted function. Finite sum distributivity and commutative ring
algebra match the four terms; retain every repeated allocation.
-/
/-- The split-word product of two weighted jets equals the split-word
product of the two weights and the two coefficient jets.
Source: 04-calculus.tex:299–309. -/
theorem wordSplits_weight_pair_exchange {d : ℕ}
    (word : List (ComplexDerivativeSlot d))
    (A B F G : List (ComplexDerivativeSlot d) → ℂ) :
    ((wordSplits word).map fun uv =>
      ((wordSplits uv.1).map fun ab => A ab.1 * F ab.2).sum *
        ((wordSplits uv.2).map fun cd => B cd.1 * G cd.2).sum).sum =
      ((wordSplits word).map fun uv =>
        ((wordSplits uv.1).map fun ab => A ab.1 * B ab.2).sum *
          ((wordSplits uv.2).map fun cd => F cd.1 * G cd.2).sum).sum := by
  change wordConvolution (wordConvolution A F) (wordConvolution B G) word =
    wordConvolution (wordConvolution A B) (wordConvolution F G) word
  induction word generalizing A B F G with
  | nil => simp [wordConvolution, wordSplits] <;> ring
  | cons slot word ih =>
      rw [wordConvolution_cons, wordConvolution_cons]
      have hAF : (fun u => wordConvolution A F (slot :: u)) =
          (fun u => wordConvolution (fun a => A (slot :: a)) F u +
            wordConvolution A (fun f => F (slot :: f)) u) := by
        funext u
        exact wordConvolution_cons A F slot u
      have hBG : (fun u => wordConvolution B G (slot :: u)) =
          (fun u => wordConvolution (fun b => B (slot :: b)) G u +
            wordConvolution B (fun g => G (slot :: g)) u) := by
        funext u
        exact wordConvolution_cons B G slot u
      have hAB : (fun u => wordConvolution A B (slot :: u)) =
          (fun u => wordConvolution (fun a => A (slot :: a)) B u +
            wordConvolution A (fun b => B (slot :: b)) u) := by
        funext u
        exact wordConvolution_cons A B slot u
      have hFG : (fun u => wordConvolution F G (slot :: u)) =
          (fun u => wordConvolution (fun f => F (slot :: f)) G u +
            wordConvolution F (fun g => G (slot :: g)) u) := by
        funext u
        exact wordConvolution_cons F G slot u
      rw [hAF, wordConvolution_add_left, hBG, wordConvolution_add_right,
        hAB, wordConvolution_add_left, hFG, wordConvolution_add_right]
      rw [ih (fun a => A (slot :: a)) B F G,
        ih A B (fun f => F (slot :: f)) G,
        ih A (fun b => B (slot :: b)) F G,
        ih A B F (fun g => G (slot :: g))]
      ring

end Hilbert16.PacketCalculus.SourceAlgebra
