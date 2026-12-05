.PHONY: all clean

all:
	agda --build-library

clean:
	rm -rf _build
	find . -name '*.agdai' -delete
