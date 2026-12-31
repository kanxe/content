import VersoManual

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "两次代入就够了" =>

T 表示测试函数的集合，v 和 d 分别取函数值与导数值。设 u 的取值为一、导数为零，w 则相反。点击 constructor 查看两个方向，再点击 have 查看代入后的等式。

```lean
theorem twoTests {T R : Type} [Mul R] [Zero R] [One R]
    (p q : R) (v d : T → R)
    (u w : T)
    (u₀ : v u = 1) (u₁ : d u = 0)
    (w₀ : v w = 0) (w₁ : d w = 1)
    (mulZero : ∀ x : R, x * 0 = 0)
    (zeroMul : ∀ x : R, 0 * x = 0)
    (mulOne : ∀ x : R, x * 1 = x) :
    (∀ g, p * d g = q * v g) ↔
      p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hp := h w
    have hq := h u
    rw [w₁, w₀, mulOne, mulZero] at hp
    rw [u₁, u₀, mulZero, mulOne] at hq
    exact ⟨hp, hq.symm⟩
  · intro h g
    rw [h.1, h.2, zeroMul, zeroMul]
```
