import Std

/-! Scalars use the standard library's commutative field and linear order laws.
Natural casts always use the field's canonical semiring map. -/
namespace SpectralSIT
open Lean.Grind Std
attribute [local instance] Semiring.natCast

class Archimedean (K : Type) [Field K] [LT K] : Prop where
  unbounded : ∀ x : K, ∃ n : Nat, x < (n : K)

instance : Archimedean Rat where
  unbounded x := by
    refine ⟨(x.floor + 1).toNat, ?_⟩
    exact Std.lt_of_lt_of_le (Rat.lt_floor_add_one x)
      (Rat.intCast_le_intCast.mpr (by omega))

def IsLUB {K : Type} [LE K] (S : K → Prop) (u : K) : Prop :=
  (∀ x, S x → x ≤ u) ∧ ∀ b, (∀ x, S x → x ≤ b) → u ≤ b

def IsGLB {K : Type} [LE K] (S : K → Prop) (d : K) : Prop :=
  (∀ x, S x → d ≤ x) ∧ ∀ b, (∀ x, S x → b ≤ x) → b ≤ d

/-- Least-upper-bound property, used to construct sums and width suprema. -/
class OrderComplete (K : Type) [LE K] : Prop where
  lub : ∀ S : K → Prop, (∃ x, S x) → (∃ b, ∀ x, S x → x ≤ b) → ∃ u, IsLUB S u

structure Complex (K : Type) where
  re : K
  im : K

variable {K I H : Type} [Field K]

namespace Complex
instance : Add (Complex K) := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Mul (Complex K) :=
  ⟨fun z w => ⟨z.re*w.re - z.im*w.im, z.re*w.im + z.im*w.re⟩⟩
def conj (z : Complex K) : Complex K := ⟨z.re, -z.im⟩
def normSq (z : Complex K) : K := z.re^2 + z.im^2

theorem conj_conj (z : Complex K) : z.conj.conj = z := by
  unfold conj
  congr 1
  grind

theorem conj_add (z w : Complex K) : (z + w).conj = z.conj + w.conj := by
  change Complex.mk _ (-(z.im + w.im)) = Complex.mk _ (-z.im + -w.im)
  congr 1
  grind

theorem conj_mul (z w : Complex K) : (z * w).conj = z.conj * w.conj := by
  change Complex.mk (z.re*w.re - z.im*w.im) (-(z.re*w.im + z.im*w.re)) =
    Complex.mk (z.re*w.re - (-z.im)*(-w.im)) (z.re*(-w.im) + (-z.im)*w.re)
  congr 1 <;> grind
end Complex

def total (xs : List I) (f : I → K) : K := (xs.map f).sum

theorem total_add (xs : List I) (f g : I → K) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total, Semiring.add_zero]
  | cons i xs ih =>
    change (f i + g i) + total xs _ = (f i + total xs f) + (g i + total xs g)
    rw [ih]
    grind

theorem total_scale (xs : List I) (a : K) (f : I → K) :
    total xs (fun i => a * f i) = a * total xs f := by
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons i xs ih =>
    change a * f i + total xs _ = a * (f i + total xs f)
    rw [ih]
    grind

theorem total_swap (xs : List I) (ys : List H) (f : I → H → K) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => (0 : K))
    induction ys <;> simp [total, AddCommMonoid.zero_add] at *
    assumption
  | cons i xs ih =>
    change total ys (f i) + total xs _ =
      total ys (fun j => f i j + total xs (fun k => f k j))
    rw [ih, total_add]

theorem total_perm {xs ys : List I} (h : xs.Perm ys) (f : I → K) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (_ + ·) ih
  | swap x y l =>
    change f y + (f x + total l f) = f x + (f y + total l f)
    grind
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- The entries can be (m,u) blocks or individual angular coordinates. -/
def quadratic (xs : List I) (w : I → K) (z : I → Complex K) : K :=
  total xs fun i => w i * (z i).normSq

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem Complex.normSq_nonneg (z : Complex K) : 0 ≤ z.normSq := by
  have hr : 0 ≤ z.re^2 := OrderedRing.sq_nonneg
  have hi : 0 ≤ z.im^2 := OrderedRing.sq_nonneg
  unfold Complex.normSq
  grind

theorem total_mono (xs : List I) {f g : I → K} (h : ∀ i, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    change f i + total xs f ≤ g i + total xs g
    have := h i
    grind

theorem total_nonneg (xs : List I) {f : I → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons i xs ih =>
    change 0 ≤ f i + total xs f
    have := h i
    grind

theorem total_subset {xs ys : List I} {f : I → K} (h : ∀ i, 0 ≤ f i)
    (nd : xs.Nodup) (sub : ∀ i, i ∈ xs → i ∈ ys) : total xs f ≤ total ys f := by
  classical
  induction xs generalizing ys with
  | nil => exact total_nonneg ys h
  | cons i xs ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp nd
    rw [total_perm (List.perm_cons_erase (sub i (.head _))) f]
    change f i + total xs f ≤ f i + total (ys.erase i) f
    apply OrderedAdd.add_le_right
    apply ih ht
    intro j hj
    exact (List.mem_erase_of_ne (show j ≠ i from fun e => hi (e ▸ hj))).mpr
      (sub j (.tail _ hj))

end SpectralSIT
