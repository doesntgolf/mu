; ^ puts codata that's all there below a layer, so append ends with ys
let append xs ys =
	corecur app(l = xs) do
	l [
		~#cons (x, t) -> #cons (x, app t),
		~#nil -> ys [~#nil -> #nil, ~#cons (y, t) -> #cons (y, ^t)]
	]
in
append (~#cons (#a, ~#nil)) (~#cons (#b, ~#cons (#c, ~#nil)))
