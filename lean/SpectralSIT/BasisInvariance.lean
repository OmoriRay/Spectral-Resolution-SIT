import SpectralSIT.Basic

namespace SpectralSIT
open Lean.Grind

variable {K : Type} [Field K] {n : Nat}

abbrev Matrix (K : Type) (n : Nat) := Fin n → Fin n → K

def dot (x y : Fin n → K) : K := total (List.finRange n) fun i => x i * y i
def normSq (x : Fin n → K) : K := dot x x
def applyMat (O : Matrix K n) (x : Fin n → K) (i : Fin n) : K := dot (O i) x
def transpose (O : Matrix K n) (i j : Fin n) := O j i

/-- Entrywise OᵀO = I, with no assumption on the image of any vector. -/
def Orthogonal (O : Matrix K n) : Prop :=
  ∀ i j, dot (transpose O i) (transpose O j) = if i = j then 1 else 0

theorem dot_comm (x y : Fin n → K) : dot x y = dot y x := by
  unfold dot
  apply congrArg (total _)
  funext i
  grind

theorem dot_adjoint (O : Matrix K n) (x y : Fin n → K) :
    dot x (applyMat O y) = dot y (applyMat (transpose O) x) := by
  unfold applyMat dot transpose
  simp only [← total_scale]
  rw [total_swap]
  apply congrArg (total _)
  funext i
  apply congrArg (total _)
  funext j
  grind

theorem delta_sum (xs : List (Fin n)) (nd : xs.Nodup) (i : Fin n) (x : Fin n → K) :
    total xs (fun j => (if i = j then 1 else 0 : K) * x j) =
      if i ∈ xs then x i else 0 := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    obtain ⟨hj, ht⟩ := List.nodup_cons.mp nd
    change (if i = j then 1 else 0 : K) * x j + total xs _ = _
    rw [ih ht]
    by_cases h : i = j
    · subst j
      simp [hj, Semiring.one_mul, Semiring.add_zero]
    · simp [h, Semiring.zero_mul, AddCommMonoid.zero_add]

theorem transpose_left_inverse {O : Matrix K n} (h : Orthogonal O) (x : Fin n → K) :
    applyMat (transpose O) (applyMat O x) = x := by
  funext i
  change dot (transpose O i) (applyMat O x) = x i
  rw [dot_adjoint, dot_comm]
  change total (List.finRange n) (fun j => dot (transpose O j) (transpose O i) * x j) = _
  have col (j : Fin n) : dot (transpose O j) (transpose O i) =
      if i = j then 1 else 0 := by rw [dot_comm, h i j]
  simp only [col]
  rw [delta_sum _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange _)]

theorem orthogonal_norm {O : Matrix K n} (h : Orthogonal O) (q : Fin n → K) :
    normSq (applyMat O q) = normSq q := by
  unfold normSq
  rw [dot_adjoint, transpose_left_inverse h]

theorem basis_invariance {O : Matrix K n} (h : Orthogonal O) (q : Fin n → K) :
    normSq (fun i => 2 * applyMat O q i) = 4 * normSq q := by
  rw [← orthogonal_norm h q]
  unfold normSq dot
  rw [← total_scale]
  apply congrArg (total _)
  funext i
  grind

/-- Swap the first two quaternion coordinates, fixing the last two. -/
def swap12 : Matrix Rat 4 := fun i j =>
  if j.val = (if i.val = 0 then 1 else if i.val = 1 then 0 else i.val) then 1 else 0

def firstAxis (i : Fin 4) : Rat := if i.val = 0 then 1 else 0

theorem coordinate_counterexample :
    Orthogonal swap12 ∧ firstAxis ≠ (fun _ => 0) ∧
    applyMat swap12 firstAxis 0 ≠ firstAxis 0 := by
  refine ⟨?_, fun h => ?_, ?_⟩
  · unfold Orthogonal
    decide +kernel
  · have e := congrFun h 0
    exact (by decide : firstAxis 0 ≠ 0) e
  · decide +kernel

end SpectralSIT
